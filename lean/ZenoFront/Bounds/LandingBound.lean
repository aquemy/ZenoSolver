/-
Copyright (c) 2026 Hother. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ZenoFront.Bounds.PriceBound

/-!
# The price bound with charges on the landings of the cities (Proposition 8.14)

The number of landings of a plan in a city `x` (`landCount`) is a natural number that every
plan has. Proposition 3.8 is used with one more term in the weights: a *charge* `ch x ∈ ℤ` on
every flight that lands in the city `x`, so that the weight of a flight `a → b` is
`q · c(b) − μ a b`, plus `ch b` when `b` is a city (`landWeight`). The walk accounting of
Proposition 3.8 does not read the weights: the legs of every plane still weigh at least
`V M C_G`. Their total is now `q · cost − (prices of all legs) + ∑ x, ch x · (landings in x)`,
and the route accounting, which reads the prices only, is unchanged. Hence

  `p · v + t · ρ C_G ≤ q · cost + ∑ x, ch x · (landings in x)` for every `v ≤ V M C_G`
  (`Feasible.price_bound_landings`),

for **every** feasible plan of makespan at most `M`: no restriction is in the network or in the
walks. A restriction on the plans is used only afterwards, to bound the last term. A *box* gives
every city a range `lo ≤ · ≤ hi` (`hi` may be absent). For a plan whose landings are in the box,
`ch x · (landings in x) ≤ ch x · k x`, where `k x = hi x` if `ch x ≥ 0` and `k x = lo x` if
`ch x < 0` (`boxEnd`), provided that `hi x` is given wherever `ch x > 0` (`chargeSideOK`). So

  `p · v + t · ρ C_G − ∑ x, ch x · k x ≤ q · cost` (`Feasible.price_bound_landings_of_mem`).

## Main results

* `ZenoFront.landCount`: the number of landings of a plan in a city;
  `ZenoFront.landCount_eq_count`: it is the multiplicity of the city in the central landings of
  the plan (`planLandings`).
* `ZenoFront.landWeight`: the weights with charges on the landings.
* `ZenoFront.GFeasible.price_bound_landings`, `ZenoFront.GFeasible.price_bound_landings_of_mem`:
  (a) and (b) for the plans of a flight graph (Proposition 8.16(a)), of which the statements for
  networks are the case `U = N.toGraph`.
* `ZenoFront.Feasible.price_bound_landings`: **Proposition 8.14(a)**.
* `ZenoFront.LandBox`, `ZenoFront.InBox`: the boxes, and the plans of a box.
* `ZenoFront.Feasible.price_bound_landings_of_mem`: **Proposition 8.14(b)**.
* `ZenoFront.Feasible.price_bound_landings_tri`: **Proposition 8.14(c)**, from walk and route
  bounds of a network with the same hub durations and a central table that is nowhere longer.
-/

@[expose] public section

namespace ZenoFront

open Finset

variable {n t p : ℕ}

/-- `1` if the leg lands in the city `x`, `0` otherwise. -/
def legLands (x : Fin n) (ℓ : Leg n t) : ℕ := if ℓ.dst = .city x then 1 else 0

/-- The number of landings of a plan in the city `x`, over all its planes. -/
def landCount (x : Fin n) (P : Plan n t p) : ℕ := ∑ k, ((P k).map (legLands x)).sum

/-- The landings of a list of legs in the city `x` are the multiplicity of `x` in its central
landings (`routeLandings`). -/
theorem sum_legLands_eq_count (x : Fin n) : ∀ legs : List (Leg n t),
    (legs.map (legLands x)).sum = (routeLandings legs).count x
  | [] => by simp [routeLandings]
  | ⟨src, dst, dep, arr, pax⟩ :: rest => by
    have ih := sum_legLands_eq_count x rest
    simp only [List.map_cons, List.sum_cons, ih, legLands]
    cases dst with
    | ci => simp [routeLandings]
    | cg => simp [routeLandings]
    | city i =>
      by_cases h : i = x
      · subst h
        simp [routeLandings, add_comm]
      · have h' : x ≠ i := fun e => h e.symm
        simp [routeLandings, h, Multiset.count_cons_of_ne h']

/-- **The count of landings is the multiplicity in the central landings of the plan**
(`planLandings`, the multiset of Theorem 4.4 and of Theorem 5.24): `landCount x P` is the number
of times `x` occurs in it. -/
theorem landCount_eq_count (x : Fin n) (P : Plan n t p) :
    landCount x P = (planLandings P).count x := by
  simp only [landCount, planLandings, sum_legLands_eq_count, Multiset.count_sum']

/-- The charge of a location: `ch x` at the city `x`, `0` at a hub. -/
def locCharge (ch : Fin n → ℤ) : Loc n → ℤ
  | .city i => ch i
  | _ => 0

/-- The weight of the price bound with charges `ch` on the landings: `q · c(b) − μ a b` for a
flight `a → b`, plus `ch b` when `b` is a city. -/
def landWeight (c : Fin n → ℕ) (q : ℕ) (μ : Loc n → Loc n → ℕ) (ch : Fin n → ℤ) (a b : Loc n) :
    ℤ :=
  priceWeight c q μ a b + locCharge ch b

/-- The charge of the destination of a leg, as a sum over the cities. -/
theorem locCharge_dst (ch : Fin n → ℤ) (ℓ : Leg n t) :
    locCharge ch ℓ.dst = ∑ x, ch x * (legLands x ℓ : ℤ) := by
  unfold legLands
  cases h : ℓ.dst with
  | ci => simp [locCharge]
  | cg => simp [locCharge]
  | city i => simp [locCharge, Loc.city.injEq, Finset.sum_ite_eq]

/-- The charged weights of a list of legs sum to `q` times their landing costs, minus their
prices, plus the charge of every city times their landings in it. -/
theorem sum_legWeight_landWeight (c : Fin n → ℕ) (q : ℕ) (μ : Loc n → Loc n → ℕ)
    (ch : Fin n → ℤ) :
    ∀ legs : List (Leg n t), (legs.map (legWeight (landWeight c q μ ch))).sum =
      q * ((legs.map (landCost c)).sum : ℤ) - ((legs.map (legPrice μ)).sum : ℤ) +
        ∑ x, ch x * ((legs.map (legLands x)).sum : ℤ)
  | [] => by simp
  | ℓ :: rest => by
    have ih := sum_legWeight_landWeight c q μ ch rest
    simp only [List.map_cons, List.sum_cons, ih]
    push_cast
    simp only [legWeight, landWeight, priceWeight, legPrice, landCost_eq_locCost, locCharge_dst,
      mul_add, Finset.sum_add_distrib]
    ring

/-- **The price bound with charges on the landings, on a flight graph (Proposition 8.14(a) for
`GFeasible`).** Let `V` be a walk bound of `U` up to `M` for the weights `q · c(b) − μ a b`, plus
`ch b` on the flights that land in a city `b`, and `ρ` a route bound of `U` for the prices `μ`.
Every feasible plan of `U` of makespan at most `M` satisfies
`p · v + t · ρ C_G ≤ q · cost + ∑ x, ch x · (landings in x)` for every `v ≤ V M C_G`. Nothing is
assumed on the graph, on the signs of the charges, or on the plan. -/
theorem GFeasible.price_bound_landings {U : FlightGraph n} {c : Fin n → ℕ} {q M : ℕ}
    {μ : Loc n → Loc n → ℕ} {ch : Fin n → ℤ} {V : ℕ → Loc n → WithTop ℤ} {ρ : Loc n → ℤ}
    (hV : U.IsWalkBound M (landWeight c q μ ch) V) (hρ : U.IsRouteBound μ ρ) {v : ℤ}
    (hv : (v : WithTop ℤ) ≤ V M .cg) {P : Plan n t p} (hP : GFeasible U P)
    (hM : planMakespan P ≤ M) :
    p * v + t * ρ .cg ≤ q * planCost c P + ∑ x, ch x * (landCount x P : ℤ) := by
  have hplanes := hP.walk_bound_le hV hv hM
  have hw : ∑ k, ((P k).map (legWeight (landWeight c q μ ch))).sum =
      q * (planCost c P : ℤ) - ((∑ k, ((P k).map (legPrice μ)).sum : ℕ) : ℤ) +
        ∑ x, ch x * (landCount x P : ℤ) := by
    simp only [sum_legWeight_landWeight, planCost, landCount, Finset.sum_add_distrib,
      Finset.sum_sub_distrib]
    push_cast
    rw [Finset.mul_sum, Finset.sum_comm (γ := Fin p)]
    simp only [Finset.mul_sum]
  have hpax := hP.route_bound_le hρ
  rw [hw] at hplanes
  linarith

/-- **Proposition 8.14(a) (price bound with charges on the landings).** Let `V` be a walk bound
up to `M` for the weights `q · c(b) − μ a b`, plus `ch b` on the flights that land in a city
`b`, and `ρ` a route bound for the prices `μ`. Every feasible plan of makespan at most `M`
satisfies `p · v + t · ρ C_G ≤ q · cost + ∑ x, ch x · (landings in x)` for every `v ≤ V M C_G`.
Nothing is assumed on the central flights, on the signs of the charges, or on the plan. -/
theorem Feasible.price_bound_landings {N : Network n} {c : Fin n → ℕ} {q M : ℕ}
    {μ : Loc n → Loc n → ℕ} {ch : Fin n → ℤ} {V : ℕ → Loc n → WithTop ℤ} {ρ : Loc n → ℤ}
    (hV : N.IsWalkBound M (landWeight c q μ ch) V) (hρ : N.IsRouteBound μ ρ) {v : ℤ}
    (hv : (v : WithTop ℤ) ≤ V M .cg) {P : Plan n t p} (hP : Feasible N P)
    (hM : planMakespan P ≤ M) :
    p * v + t * ρ .cg ≤ q * planCost c P + ∑ x, ch x * (landCount x P : ℤ) :=
  ((feasible_iff_gFeasible N P).mp hP).price_bound_landings
    (Network.isWalkBound_iff_toGraph.mp hV) (Network.isRouteBound_iff_toGraph.mp hρ) hv hM

/-! ### Boxes -/

/-- A **box**: for every city, the least number of landings and, if any, the largest. -/
abbrev LandBox (n : ℕ) := Fin n → ℕ × Option ℕ

/-- The box of all plans. -/
def LandBox.all (n : ℕ) : LandBox n := fun _ => (0, none)

/-- The landings of the plan are in the box. -/
def InBox (B : LandBox n) (P : Plan n t p) : Prop :=
  ∀ x, (B x).1 ≤ landCount x P ∧ ∀ h ∈ (B x).2, landCount x P ≤ h

theorem inBox_all (P : Plan n t p) : InBox (LandBox.all n) P := fun _ => ⟨Nat.zero_le _, by
  simp [LandBox.all]⟩

/-- The end of the range of a city that a charge reads: the upper end for a charge `≥ 0` (`0` if
absent), the lower end for a charge `< 0`. -/
def boxEnd (B : LandBox n) (ch : Fin n → ℤ) (x : Fin n) : ℕ :=
  if 0 ≤ ch x then (B x).2.getD 0 else (B x).1

/-- Every city with a charge `> 0` has an upper end. -/
def chargeSideOK (B : LandBox n) (ch : Fin n → ℤ) : Bool :=
  decide (∀ x, ch x ≤ 0 ∨ (B x).2.isSome = true)

/-- The charge times the landings is at most the charge times the end of the range. -/
theorem charge_mul_le {ch : ℤ} {L lo : ℕ} {hi : Option ℕ} (hlo : lo ≤ L)
    (hhi : ∀ h ∈ hi, L ≤ h) (hside : ch ≤ 0 ∨ hi.isSome = true) :
    ch * (L : ℤ) ≤ ch * ((if 0 ≤ ch then hi.getD 0 else lo : ℕ) : ℤ) := by
  split_ifs with h0
  · rcases hside with hneg | hsome
    · have : ch = 0 := le_antisymm hneg h0
      simp [this]
    · obtain ⟨h, rfl⟩ := Option.isSome_iff_exists.mp hsome
      have hL : (L : ℤ) ≤ h := by exact_mod_cast hhi h rfl
      simpa using mul_le_mul_of_nonneg_left hL h0
  · have hneg : ch ≤ 0 := (not_le.mp h0).le
    have hL : (lo : ℤ) ≤ L := by exact_mod_cast hlo
    exact mul_le_mul_of_nonpos_left hL hneg

/-- **The plans of a box, on a flight graph (Proposition 8.14(b) for `GFeasible`).** Under the
hypotheses of `GFeasible.price_bound_landings`, let the landings of the plan be in the box `B`,
and let every city with a charge `> 0` have an upper end. Then
`p · v + t · ρ C_G − ∑ x, ch x · k x ≤ q · cost`, where `k x` is the upper end of the range of
`x` for a charge `≥ 0` and its lower end for a charge `< 0`. -/
theorem GFeasible.price_bound_landings_of_mem {U : FlightGraph n} {c : Fin n → ℕ} {q M : ℕ}
    {μ : Loc n → Loc n → ℕ} {ch : Fin n → ℤ} {V : ℕ → Loc n → WithTop ℤ} {ρ : Loc n → ℤ}
    (hV : U.IsWalkBound M (landWeight c q μ ch) V) (hρ : U.IsRouteBound μ ρ) {v : ℤ}
    (hv : (v : WithTop ℤ) ≤ V M .cg) {P : Plan n t p} (hP : GFeasible U P)
    (hM : planMakespan P ≤ M) {B : LandBox n} (hB : InBox B P)
    (hside : chargeSideOK B ch = true) :
    p * v + t * ρ .cg - ∑ x, ch x * (boxEnd B ch x : ℤ) ≤ q * planCost c P := by
  have h := hP.price_bound_landings hV hρ hv hM
  have hside' : ∀ x, ch x ≤ 0 ∨ (B x).2.isSome = true := by simpa [chargeSideOK] using hside
  have h' : ∑ x, ch x * (landCount x P : ℤ) ≤ ∑ x, ch x * (boxEnd B ch x : ℤ) :=
    Finset.sum_le_sum fun x _ => charge_mul_le (hB x).1 (hB x).2 (hside' x)
  linarith

/-- **Proposition 8.14(b) (the plans of a box).** Under the hypotheses of (a), let the landings
of the plan be in the box `B`, and let every city with a charge `> 0` have an upper end. Then
`p · v + t · ρ C_G − ∑ x, ch x · k x ≤ q · cost`, where `k x` is the upper end of the range of
`x` for a charge `≥ 0` and its lower end for a charge `< 0`. -/
theorem Feasible.price_bound_landings_of_mem {N : Network n} {c : Fin n → ℕ} {q M : ℕ}
    {μ : Loc n → Loc n → ℕ} {ch : Fin n → ℤ} {V : ℕ → Loc n → WithTop ℤ} {ρ : Loc n → ℤ}
    (hV : N.IsWalkBound M (landWeight c q μ ch) V) (hρ : N.IsRouteBound μ ρ) {v : ℤ}
    (hv : (v : WithTop ℤ) ≤ V M .cg) {P : Plan n t p} (hP : Feasible N P)
    (hM : planMakespan P ≤ M) {B : LandBox n} (hB : InBox B P)
    (hside : chargeSideOK B ch = true) :
    p * v + t * ρ .cg - ∑ x, ch x * (boxEnd B ch x : ℤ) ≤ q * planCost c P :=
  ((feasible_iff_gFeasible N P).mp hP).price_bound_landings_of_mem
    (Network.isWalkBound_iff_toGraph.mp hV) (Network.isRouteBound_iff_toGraph.mp hρ) hv hM hB
    hside

/-- **Proposition 8.14(c) (shorter central flights).** The bound of (b) from walk and route
bounds of a network `N'` with the hub durations of `N` and a central table that is nowhere
longer: under (T), the least table that (T) allows, or the table of a certificate that lists
central flights. -/
theorem Feasible.price_bound_landings_tri {N N' : Network n} (hd : N'.d = N.d)
    (hdb : N'.dbar = N.dbar) (hdc : ∀ i j, N'.dc i j ≤ N.dc i j) {c : Fin n → ℕ} {q M : ℕ}
    {μ : Loc n → Loc n → ℕ} {ch : Fin n → ℤ} {V : ℕ → Loc n → WithTop ℤ} {ρ : Loc n → ℤ}
    (hV : N'.IsWalkBound M (landWeight c q μ ch) V) (hρ : N'.IsRouteBound μ ρ) {v : ℤ}
    (hv : (v : WithTop ℤ) ≤ V M .cg) {P : Plan n t p} (hP : Feasible N P)
    (hM : planMakespan P ≤ M) {B : LandBox n} (hB : InBox B P)
    (hside : chargeSideOK B ch = true) :
    p * v + t * ρ .cg - ∑ x, ch x * (boxEnd B ch x : ℤ) ≤ q * planCost c P :=
  hP.price_bound_landings_of_mem (Network.IsWalkBound.of_dc_le hd hdb hdc hV)
    (Network.IsRouteBound.of_network (N := N) hρ) hv hM hB hside

end ZenoFront
