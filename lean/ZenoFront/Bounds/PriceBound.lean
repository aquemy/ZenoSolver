/-
Copyright (c) 2026 Hother. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ZenoFront.Bounds.WorkBound
public import ZenoFront.Extensions.Graph

/-!
# The price bound (Proposition 3.8)

A lower bound on the cost of every feasible plan of makespan at most `M`, for **any** central
table, from *prices* `μ a b ∈ ℕ` on the flights and a denominator `q`.

The weight of a flight `a → b` is `q · c(b) − μ a b ∈ ℤ` (`priceWeight`), where `c(b)` is the
landing cost at `b` (`locCost`, `0` at a hub). Two families of numbers are asked for, each by
local inequalities that a checker decides one flight at a time:

* a **walk bound** (`Network.IsWalkBound`) `V τ x ∈ WithTop ℤ` for `τ ≤ M`, with `V 0 C_I ≤ 0`,
  `V (τ + 1) x ≤ V τ x` (waiting) and `V (τ + δ) b ≤ V τ a + w a b` for every flight `a → b` of
  duration `δ` with `τ + δ ≤ M`. `⊤` stands for "no walk is known to reach `x` by `τ`".
* a **route bound** (`Network.IsRouteBound`) `ρ x ∈ ℤ`, with `ρ C_I ≤ 0` and
  `ρ b ≤ ρ a + μ a b` for every flight `a → b`.

Along a route from `x` at `τ`, the walk bound at the route's end is at most `V τ x` plus the
weights of its legs (`Network.IsWalkBound.route_le`), so the legs of every plane weigh at least
`V M C_G` (`Network.IsWalkBound.le_planeSum`). Along a route, `ρ` at its end is at most `ρ` at its
start plus the prices of its legs (`Network.IsRouteBound.route_le`), so the legs carrying every
passenger cost at least `ρ C_G` in prices. The prices are natural numbers and a leg carries one
passenger (`sum_paxLegs_le`): the prices of all the legs are at least `t · ρ C_G`. Summing the
weights over the planes, `q · cost − (prices of all legs) ≥ p · V M C_G`, hence

  `p · v + t · ρ C_G ≤ q · cost` for every `v ≤ V M C_G` (`Feasible.price_bound`).

Nothing is assumed on the central table, and flights of duration `0` are allowed.

The bound is proved for the plans of a **flight graph** (`GFeasible`, `FlightGraph.IsWalkBound`,
`FlightGraph.IsRouteBound`, `GFeasible.price_bound`): the proof reads a leg only as a flight of
its duration. A network has the flights and the plans of its flight graph `Network.toGraph`, so
the statements for networks are the case `U = N.toGraph` (`Network.isWalkBound_iff_toGraph`,
`Network.isRouteBound_iff_toGraph`). A walk bound that does not depend on the time
(`FlightGraph.IsFreeWalkBound`) is a walk bound up to every level.

A walk bound of a network whose flights are shorter is a walk bound
(`Network.IsWalkBound.mono`): a checker may verify the inequalities on the least table that (T)
allows and conclude for every table under (T) (`Feasible.price_bound_hub2`). With no landing cost
the bound proves that no plan has makespan at most `M` (`Feasible.lt_makespan_of_price`).

## Main results

* `ZenoFront.FlightGraph.IsWalkBound`, `ZenoFront.FlightGraph.IsRouteBound`,
  `ZenoFront.GFeasible.price_bound`: the price bound on a flight graph (Proposition 8.16(a));
  `ZenoFront.FlightGraph.IsWalkBound.mono`, `ZenoFront.FlightGraph.IsRouteBound.mono`;
  `ZenoFront.GFeasible.lt_makespan_of_top`, `ZenoFront.GFeasible.lt_makespan_of_price`.
* `ZenoFront.FlightGraph.IsFreeWalkBound`, `ZenoFront.FlightGraph.IsFreeWalkBound.isWalkBound`:
  walk bounds without time.
* `ZenoFront.Network.IsWalkBound`, `ZenoFront.Network.IsRouteBound`: the hypotheses.
* `ZenoFront.Feasible.price_bound`: **Proposition 3.8**, `p · v + t · ρ C_G ≤ q · cost`.
* `ZenoFront.Feasible.price_bound_ceil`: for `q ≥ 1`, `⌈(p · v + t · ρ C_G) / q⌉ ≤ cost`.
* `ZenoFront.Network.IsWalkBound.mono`, `ZenoFront.Network.IsWalkBound.of_dc_le`: a walk bound
  of a network with shorter flights is a walk bound.
* `ZenoFront.Network.triLower`, `ZenoFront.Network.aTriHub2_iff_triLower_le`: the least central
  table that (T) allows, `max(|d i − d j|, |d̄ i − d̄ j|)`; `ZenoFront.Feasible.price_bound_hub2`:
  under (T), walk and route bounds verified on that table bound the cost.
* `ZenoFront.Feasible.lt_makespan_of_price`: with weights `−μ`, if `p · v + t · ρ C_G > 0`
  every feasible plan has makespan above `M`; `ZenoFront.Feasible.lt_makespan_of_top`: if
  `V M C_G = ⊤` and `p ≥ 1`, likewise.
-/

@[expose] public section

namespace ZenoFront

open Finset

variable {n t p : ℕ}

/-! ### Weights and prices of legs -/

/-- The landing cost of a leg is the landing cost (`locCost`) of its destination. -/
theorem landCost_eq_locCost (c : Fin n → ℕ) (ℓ : Leg n t) : landCost c ℓ = locCost c ℓ.dst := rfl

/-- The weight of a leg, for weights `w` on the pairs of locations. -/
def legWeight (w : Loc n → Loc n → ℤ) (ℓ : Leg n t) : ℤ := w ℓ.src ℓ.dst

/-- The price of a leg, for prices `μ` on the pairs of locations. -/
def legPrice (μ : Loc n → Loc n → ℕ) (ℓ : Leg n t) : ℕ := μ ℓ.src ℓ.dst

/-- The weight of the price bound: `q · c(b) − μ a b` for a flight `a → b`. -/
def priceWeight (c : Fin n → ℕ) (q : ℕ) (μ : Loc n → Loc n → ℕ) (a b : Loc n) : ℤ :=
  q * locCost c b - μ a b

/-- The price weights of a list of legs sum to `q` times their landing costs minus their
prices. -/
theorem sum_legWeight_priceWeight (c : Fin n → ℕ) (q : ℕ) (μ : Loc n → Loc n → ℕ) :
    ∀ legs : List (Leg n t), (legs.map (legWeight (priceWeight c q μ))).sum =
      q * ((legs.map (landCost c)).sum : ℤ) - ((legs.map (legPrice μ)).sum : ℤ)
  | [] => by simp
  | ℓ :: rest => by
    have ih := sum_legWeight_priceWeight c q μ rest
    simp only [List.map_cons, List.sum_cons, ih]
    push_cast
    simp only [legWeight, priceWeight, legPrice, landCost_eq_locCost]
    ring

/-! ### Flight graphs

The bound is proved once, for the plans of a flight graph (`GFeasible`). A network is the flight
graph `Network.toGraph`, with the same flights and the same plans (`feasible_iff_gFeasible`), so
the statements for networks below are the case `U = N.toGraph`. -/

/-- A leg of a flight graph arrives no earlier than it leaves. -/
theorem GFlies.dep_le_arr {U : FlightGraph n} {ℓ : Leg n t} (h : GFlies U ℓ) : ℓ.dep ≤ ℓ.arr := by
  obtain ⟨τ, -, h⟩ := h
  omega

/-- A **walk bound** of a flight graph up to time `M` for weights `w` on the flights: `V τ x` is
at most the weight of every walk of flights that leaves `C_I` at time `0` and is in `x` at time
`τ ≤ M` (`⊤` when no bound is claimed). The three conditions are local: the start, waiting one
unit of time, and every flight `a → b` of duration `δ` that arrives by `M`. Nothing is asked of
the graph: it may be directed, have a flight between the hubs, and flights of duration `0`. -/
structure FlightGraph.IsWalkBound (U : FlightGraph n) (M : ℕ) (w : Loc n → Loc n → ℤ)
    (V : ℕ → Loc n → WithTop ℤ) : Prop where
  start : V 0 .ci ≤ 0
  wait : ∀ τ x, τ < M → V (τ + 1) x ≤ V τ x
  fly : ∀ a b δ τ, U.dur a b = some δ → τ + δ ≤ M → V (τ + δ) b ≤ V τ a + (w a b : WithTop ℤ)

/-- Waiting never increases a walk bound. -/
theorem FlightGraph.IsWalkBound.wait_le {U : FlightGraph n} {M : ℕ} {w : Loc n → Loc n → ℤ}
    {V : ℕ → Loc n → WithTop ℤ} (hV : U.IsWalkBound M w V) {x : Loc n} {τ σ : ℕ} (hτσ : τ ≤ σ)
    (hσ : σ ≤ M) : V σ x ≤ V τ x := by
  induction σ, hτσ using Nat.le_induction with
  | base => exact le_rfl
  | succ σ hτσ ih => exact (hV.wait σ x (by omega)).trans (ih (by omega))

/-- A walk bound up to `M` is a walk bound up to every `m ≤ M`. -/
theorem FlightGraph.IsWalkBound.of_le {U : FlightGraph n} {M m : ℕ} {w : Loc n → Loc n → ℤ}
    {V : ℕ → Loc n → WithTop ℤ} (hV : U.IsWalkBound M w V) (hm : m ≤ M) : U.IsWalkBound m w V :=
  ⟨hV.start, fun τ x hτ => hV.wait τ x (by omega),
    fun a b δ τ hd hτ => hV.fly a b δ τ hd (by omega)⟩

/-- **Along a route.** The walk bound at the end of a route of flights from `x` at time `τ` that
ends by `M` is at most `V τ x` plus the weights of its legs. -/
theorem FlightGraph.IsWalkBound.route_le {U : FlightGraph n} {M : ℕ} {w : Loc n → Loc n → ℤ}
    {V : ℕ → Loc n → WithTop ℤ} (hV : U.IsWalkBound M w V) :
    ∀ (legs : List (Leg n t)) (x : Loc n) (τ : ℕ), IsRoute x τ legs → (∀ ℓ ∈ legs, GFlies U ℓ) →
      endTime τ legs ≤ M →
      V (endTime τ legs) (finalLoc x legs) ≤
        V τ x + (((legs.map (legWeight w)).sum : ℤ) : WithTop ℤ)
  | [], x, τ, _, _, _ => by simp
  | ℓ :: rest, x, τ, hr, hf, hM => by
    obtain ⟨hsrc, hdep, hrest⟩ := hr
    have hfr : ∀ m ∈ rest, GFlies U m := fun m hm => hf m (List.mem_cons_of_mem _ hm)
    rw [endTime_cons] at hM
    have ih := hV.route_le rest ℓ.dst ℓ.arr hrest hfr hM
    have harrM : ℓ.arr ≤ M :=
      (le_endTime rest ℓ.dst ℓ.arr hrest fun m hm => (hfr m hm).dep_le_arr).trans hM
    obtain ⟨δ, hδ, harr⟩ := hf ℓ List.mem_cons_self
    have h₁ : V ℓ.arr ℓ.dst ≤ V ℓ.dep ℓ.src + (w ℓ.src ℓ.dst : WithTop ℤ) := by
      rw [harr]
      exact hV.fly _ _ δ ℓ.dep hδ (harr ▸ harrM)
    have h₂ : V ℓ.dep ℓ.src ≤ V τ x := by
      rw [hsrc]
      exact hV.wait_le hdep (by have := (hf ℓ List.mem_cons_self).dep_le_arr; omega)
    calc V (endTime τ (ℓ :: rest)) (finalLoc x (ℓ :: rest))
        = V (endTime ℓ.arr rest) (finalLoc ℓ.dst rest) := rfl
      _ ≤ V ℓ.arr ℓ.dst + (((rest.map (legWeight w)).sum : ℤ) : WithTop ℤ) := ih
      _ ≤ (V τ x + (w ℓ.src ℓ.dst : WithTop ℤ)) +
          (((rest.map (legWeight w)).sum : ℤ) : WithTop ℤ) := by
        gcongr
        exact h₁.trans (by gcongr)
      _ = V τ x + ((((ℓ :: rest).map (legWeight w)).sum : ℤ) : WithTop ℤ) := by
        simp only [List.map_cons, List.sum_cons, legWeight, WithTop.coe_add, add_assoc]

/-- **Per plane.** The legs of a feasible plane of a flight graph that ends by `M` weigh at least
`V M C_G`. -/
theorem FlightGraph.IsWalkBound.le_planeSum {U : FlightGraph n} {M : ℕ} {w : Loc n → Loc n → ℤ}
    {V : ℕ → Loc n → WithTop ℤ} (hV : U.IsWalkBound M w V) {legs : List (Leg n t)}
    (hP : GPlaneFeasible U legs) (hM : endTime 0 legs ≤ M) :
    V M .cg ≤ (((legs.map (legWeight w)).sum : ℤ) : WithTop ℤ) := by
  have h := hV.route_le legs .ci 0 hP.route hP.flies hM
  rw [hP.ends] at h
  calc V M .cg ≤ V (endTime 0 legs) .cg := hV.wait_le hM le_rfl
    _ ≤ V 0 .ci + (((legs.map (legWeight w)).sum : ℤ) : WithTop ℤ) := h
    _ ≤ 0 + (((legs.map (legWeight w)).sum : ℤ) : WithTop ℤ) := by gcongr; exact hV.start
    _ = (((legs.map (legWeight w)).sum : ℤ) : WithTop ℤ) := zero_add _

/-- **Monotonicity in the flights.** If every flight of `U` is a flight of `U'` that lasts at
most as long, a walk bound of `U'` is a walk bound of `U`: a route of `U` is a route of `U'` with
the same departures and earlier arrivals, and waiting covers the difference. -/
theorem FlightGraph.IsWalkBound.mono {U U' : FlightGraph n} {M : ℕ} {w : Loc n → Loc n → ℤ}
    {V : ℕ → Loc n → WithTop ℤ}
    (hU : ∀ a b δ, U.dur a b = some δ → ∃ δ', δ' ≤ δ ∧ U'.dur a b = some δ')
    (h : U'.IsWalkBound M w V) : U.IsWalkBound M w V where
  start := h.start
  wait := h.wait
  fly a b δ τ hd hτ := by
    obtain ⟨δ', hle, hd'⟩ := hU a b δ hd
    calc V (τ + δ) b ≤ V (τ + δ') b := h.wait_le (by omega) hτ
      _ ≤ V τ a + (w a b : WithTop ℤ) := h.fly a b δ' τ hd' (by omega)

/-- A **walk bound without time** for weights `w` on the flights of a flight graph: `V C_I ≤ 0`
and `V b ≤ V a + w a b` along every flight `a → b`. Then `V x` is at most the weight of every walk
of flights from `C_I` to `x`, however long it lasts. -/
structure FlightGraph.IsFreeWalkBound (U : FlightGraph n) (w : Loc n → Loc n → ℤ)
    (V : Loc n → WithTop ℤ) : Prop where
  start : V .ci ≤ 0
  fly : ∀ a b δ, U.dur a b = some δ → V b ≤ V a + (w a b : WithTop ℤ)

/-- A walk bound without time is a walk bound up to every level. -/
theorem FlightGraph.IsFreeWalkBound.isWalkBound {U : FlightGraph n} {w : Loc n → Loc n → ℤ}
    {V : Loc n → WithTop ℤ} (h : U.IsFreeWalkBound w V) (M : ℕ) :
    U.IsWalkBound M w fun _ => V :=
  ⟨h.start, fun _ _ _ => le_rfl, fun a b δ _ hd _ => h.fly a b δ hd⟩

/-- A **route bound** of a flight graph for prices `μ`: `ρ C_I ≤ 0` and `ρ b ≤ ρ a + μ a b` along
every flight `a → b`. Then `ρ x` is at most the prices of every route of flights from `C_I` to
`x`. -/
structure FlightGraph.IsRouteBound (U : FlightGraph n) (μ : Loc n → Loc n → ℕ) (ρ : Loc n → ℤ) :
    Prop where
  start : ρ .ci ≤ 0
  fly : ∀ a b δ, U.dur a b = some δ → ρ b ≤ ρ a + μ a b

/-- **Along a route.** `ρ` at the end of a route of flights from `x` is at most `ρ x` plus the
prices of its legs. -/
theorem FlightGraph.IsRouteBound.route_le {U : FlightGraph n} {μ : Loc n → Loc n → ℕ}
    {ρ : Loc n → ℤ} (hρ : U.IsRouteBound μ ρ) :
    ∀ (legs : List (Leg n t)) (x : Loc n) (τ : ℕ), IsRoute x τ legs → (∀ ℓ ∈ legs, GFlies U ℓ) →
      ρ (finalLoc x legs) ≤ ρ x + ((legs.map (legPrice μ)).sum : ℤ)
  | [], x, τ, _, _ => by simp
  | ℓ :: rest, x, τ, hr, hf => by
    obtain ⟨hsrc, -, hrest⟩ := hr
    have ih := hρ.route_le rest ℓ.dst ℓ.arr hrest fun m hm => hf m (List.mem_cons_of_mem _ hm)
    obtain ⟨δ, hδ, -⟩ := hf ℓ List.mem_cons_self
    have h₁ := hρ.fly _ _ δ hδ
    subst hsrc
    simp only [finalLoc_cons, List.map_cons, List.sum_cons, legPrice, Nat.cast_add] at ih ⊢
    linarith

/-- A route bound reads only which pairs of locations are flights: if every flight of `U` is a
flight of `U'`, a route bound of `U'` is a route bound of `U`. -/
theorem FlightGraph.IsRouteBound.mono {U U' : FlightGraph n} {μ : Loc n → Loc n → ℕ}
    {ρ : Loc n → ℤ} (hU : ∀ a b δ, U.dur a b = some δ → ∃ δ', U'.dur a b = some δ')
    (h : U'.IsRouteBound μ ρ) : U.IsRouteBound μ ρ where
  start := h.start
  fly a b δ hd := by
    obtain ⟨δ', hd'⟩ := hU a b δ hd
    exact h.fly a b δ' hd'

/-- The prices of all the legs of a feasible plan of a flight graph are at least `t · ρ C_G`: the
legs carrying a passenger form a route from `C_I` to `C_G`, and a leg carries one passenger. -/
theorem GFeasible.route_bound_le {U : FlightGraph n} {μ : Loc n → Loc n → ℕ} {ρ : Loc n → ℤ}
    (hρ : U.IsRouteBound μ ρ) {P : Plan n t p} (hP : GFeasible U P) :
    t * ρ .cg ≤ ((∑ k, ((P k).map (legPrice μ)).sum : ℕ) : ℤ) := by
  have hpax : ∀ π : Fin t, ρ .cg ≤ (((paxLegs P π).map (legPrice μ)).sum : ℤ) := by
    intro π
    obtain ⟨route, hperm, hr, hfin⟩ := hP.pax π
    have hfly : ∀ ℓ ∈ route, GFlies U ℓ := by
      intro ℓ hℓ
      have hmem : ℓ ∈ allLegs P := (List.mem_filter.mp (hperm.subset hℓ)).1
      obtain ⟨k, -, hk⟩ := List.mem_flatMap.mp hmem
      exact (hP.planes k).flies ℓ hk
    have h := hρ.route_le route .ci 0 hr hfly
    rw [hfin, (hperm.map (legPrice μ)).sum_eq] at h
    have := hρ.start
    linarith
  have hsum : ∑ π : Fin t, ((paxLegs P π).map (legPrice μ)).sum ≤
      ∑ k, ((P k).map (legPrice μ)).sum :=
    (sum_paxLegs_le (legPrice μ) (allLegs P)).trans (sum_map_allLegs P _).le
  calc (t : ℤ) * ρ .cg = ∑ _π : Fin t, ρ .cg := by simp
    _ ≤ ∑ π : Fin t, ((((paxLegs P π).map (legPrice μ)).sum : ℕ) : ℤ) :=
      Finset.sum_le_sum fun π _ => hpax π
    _ = ((∑ π : Fin t, ((paxLegs P π).map (legPrice μ)).sum : ℕ) : ℤ) := by push_cast; rfl
    _ ≤ ((∑ k, ((P k).map (legPrice μ)).sum : ℕ) : ℤ) := by exact_mod_cast hsum

/-- **The accounting of the price bound, for any weights.** Let `V` be a walk bound up to `M`
for weights `w`. The weights of all the legs of a feasible plan of makespan at most `M` sum to
at least `p · v`, for every `v ≤ V M C_G`. -/
theorem GFeasible.walk_bound_le {U : FlightGraph n} {M : ℕ} {w : Loc n → Loc n → ℤ}
    {V : ℕ → Loc n → WithTop ℤ} (hV : U.IsWalkBound M w V) {v : ℤ}
    (hv : (v : WithTop ℤ) ≤ V M .cg) {P : Plan n t p} (hP : GFeasible U P)
    (hM : planMakespan P ≤ M) : p * v ≤ ∑ k, ((P k).map (legWeight w)).sum := by
  have hk : ∀ k, v ≤ ((P k).map (legWeight w)).sum := fun k =>
    WithTop.coe_le_coe.mp
      (hv.trans (hV.le_planeSum (hP.planes k) ((endTime_le_planMakespan P k).trans hM)))
  calc (p : ℤ) * v = ∑ _k : Fin p, v := by simp
    _ ≤ _ := Finset.sum_le_sum fun k _ => hk k

/-- **The price bound on a flight graph (Proposition 3.8 for `GFeasible`).** Let `V` be a walk
bound of `U` up to `M` for the weights `q · c(b) − μ a b` and `ρ` a route bound of `U` for the
prices `μ`. Every feasible plan of `U` of makespan at most `M` satisfies
`p · v + t · ρ C_G ≤ q · cost` for every `v ≤ V M C_G`. Nothing is assumed on the graph. -/
theorem GFeasible.price_bound {U : FlightGraph n} {c : Fin n → ℕ} {q M : ℕ}
    {μ : Loc n → Loc n → ℕ} {V : ℕ → Loc n → WithTop ℤ} {ρ : Loc n → ℤ}
    (hV : U.IsWalkBound M (priceWeight c q μ) V) (hρ : U.IsRouteBound μ ρ) {v : ℤ}
    (hv : (v : WithTop ℤ) ≤ V M .cg) {P : Plan n t p} (hP : GFeasible U P)
    (hM : planMakespan P ≤ M) :
    p * v + t * ρ .cg ≤ q * planCost c P := by
  have hplanes := hP.walk_bound_le hV hv hM
  have hw : ∑ k, ((P k).map (legWeight (priceWeight c q μ))).sum =
      q * (planCost c P : ℤ) - ((∑ k, ((P k).map (legPrice μ)).sum : ℕ) : ℤ) := by
    simp only [sum_legWeight_priceWeight, planCost, Finset.sum_sub_distrib]
    push_cast
    rw [Finset.mul_sum]
  have hpax := hP.route_bound_le hρ
  rw [hw] at hplanes
  linarith

/-- **A plan reaches `C_G`.** If `p ≥ 1`, the walk bound at `(M, C_G)` of every walk bound of a
flight graph is finite as soon as a feasible plan of makespan at most `M` exists. -/
theorem GFeasible.walkBound_ne_top {U : FlightGraph n} {M : ℕ} {w : Loc n → Loc n → ℤ}
    {V : ℕ → Loc n → WithTop ℤ} (hV : U.IsWalkBound M w V) (hp : 0 < p) {P : Plan n t p}
    (hP : GFeasible U P) (hM : planMakespan P ≤ M) : V M .cg ≠ ⊤ := by
  have h := hV.le_planeSum (hP.planes ⟨0, hp⟩) ((endTime_le_planMakespan P _).trans hM)
  exact ne_top_of_le_ne_top WithTop.coe_ne_top h

/-- **Infeasibility from reachability, on a flight graph.** If `p ≥ 1` and a walk bound has
`V M C_G = ⊤`, every feasible plan has makespan above `M`. -/
theorem GFeasible.lt_makespan_of_top {U : FlightGraph n} {M : ℕ} {w : Loc n → Loc n → ℤ}
    {V : ℕ → Loc n → WithTop ℤ} (hV : U.IsWalkBound M w V) (htop : V M .cg = ⊤) (hp : 0 < p)
    {P : Plan n t p} (hP : GFeasible U P) : M < planMakespan P := by
  by_contra h
  exact hP.walkBound_ne_top hV hp (not_lt.mp h) htop

/-- The weights `−μ` are the price weights without landing cost. -/
theorem priceWeight_zero (μ : Loc n → Loc n → ℕ) :
    priceWeight (fun _ => 0) 0 μ = fun a b => -(μ a b : ℤ) := by
  funext a b
  simp [priceWeight]

/-- **Infeasibility from prices, on a flight graph.** Let `V` be a walk bound up to `M` for the
weights `−μ` and `ρ` a route bound for `μ`. If `p · v + t · ρ C_G > 0` for some `v ≤ V M C_G`,
every feasible plan has makespan above `M`. -/
theorem GFeasible.lt_makespan_of_price {U : FlightGraph n} {M : ℕ} {μ : Loc n → Loc n → ℕ}
    {V : ℕ → Loc n → WithTop ℤ} {ρ : Loc n → ℤ}
    (hV : U.IsWalkBound M (fun a b => -(μ a b : ℤ)) V) (hρ : U.IsRouteBound μ ρ) {v : ℤ}
    (hv : (v : WithTop ℤ) ≤ V M .cg) (hpos : 0 < p * v + t * ρ .cg) {P : Plan n t p}
    (hP : GFeasible U P) : M < planMakespan P := by
  by_contra h
  rw [← priceWeight_zero] at hV
  have := hP.price_bound hV hρ hv (not_lt.mp h)
  simp at this
  omega

/-! ### Walk bounds -/

/-- A **walk bound** up to time `M` for weights `w` on the flights: `V τ x` is at most the weight
of every walk of flights that leaves `C_I` at time `0` and is in `x` at time `τ ≤ M` (`⊤` when no
bound is claimed). The three conditions are local: the start, waiting one unit of time, and every
flight `a → b` of duration `δ` that arrives by `M`. -/
structure Network.IsWalkBound (N : Network n) (M : ℕ) (w : Loc n → Loc n → ℤ)
    (V : ℕ → Loc n → WithTop ℤ) : Prop where
  start : V 0 .ci ≤ 0
  wait : ∀ τ x, τ < M → V (τ + 1) x ≤ V τ x
  fly : ∀ a b δ τ, N.duration a b = some δ → τ + δ ≤ M → V (τ + δ) b ≤ V τ a + (w a b : WithTop ℤ)

/-- A walk bound of a network is a walk bound of its flight graph, and conversely. -/
theorem Network.isWalkBound_iff_toGraph {N : Network n} {M : ℕ} {w : Loc n → Loc n → ℤ}
    {V : ℕ → Loc n → WithTop ℤ} : N.IsWalkBound M w V ↔ N.toGraph.IsWalkBound M w V :=
  ⟨fun h => ⟨h.start, h.wait, h.fly⟩, fun h => ⟨h.start, h.wait, h.fly⟩⟩

/-- Waiting never increases a walk bound. -/
theorem Network.IsWalkBound.wait_le {N : Network n} {M : ℕ} {w : Loc n → Loc n → ℤ}
    {V : ℕ → Loc n → WithTop ℤ} (hV : N.IsWalkBound M w V) {x : Loc n} {τ σ : ℕ} (hτσ : τ ≤ σ)
    (hσ : σ ≤ M) : V σ x ≤ V τ x :=
  (Network.isWalkBound_iff_toGraph.mp hV).wait_le hτσ hσ

/-- **Along a route.** The walk bound at the end of a route of flights from `x` at time `τ` that
ends by `M` is at most `V τ x` plus the weights of its legs. -/
theorem Network.IsWalkBound.route_le {N : Network n} {M : ℕ} {w : Loc n → Loc n → ℤ}
    {V : ℕ → Loc n → WithTop ℤ} (hV : N.IsWalkBound M w V) :
    ∀ (legs : List (Leg n t)) (x : Loc n) (τ : ℕ), IsRoute x τ legs → (∀ ℓ ∈ legs, Flies N ℓ) →
      endTime τ legs ≤ M →
      V (endTime τ legs) (finalLoc x legs) ≤
        V τ x + (((legs.map (legWeight w)).sum : ℤ) : WithTop ℤ) :=
  (Network.isWalkBound_iff_toGraph.mp hV).route_le

/-- **Per plane.** The legs of a feasible plane that ends by `M` weigh at least `V M C_G`. -/
theorem Network.IsWalkBound.le_planeSum {N : Network n} {M : ℕ} {w : Loc n → Loc n → ℤ}
    {V : ℕ → Loc n → WithTop ℤ} (hV : N.IsWalkBound M w V) {legs : List (Leg n t)}
    (hP : PlaneFeasible N legs) (hM : endTime 0 legs ≤ M) :
    V M .cg ≤ (((legs.map (legWeight w)).sum : ℤ) : WithTop ℤ) :=
  (Network.isWalkBound_iff_toGraph.mp hV).le_planeSum ⟨hP.flies, hP.route, hP.ends⟩ hM

/-! ### Route bounds -/

/-- A **route bound** for prices `μ`: `ρ C_I ≤ 0` and `ρ b ≤ ρ a + μ a b` along every flight
`a → b`. Then `ρ x` is at most the prices of every route of flights from `C_I` to `x`. -/
structure Network.IsRouteBound (N : Network n) (μ : Loc n → Loc n → ℕ) (ρ : Loc n → ℤ) :
    Prop where
  start : ρ .ci ≤ 0
  fly : ∀ a b δ, N.duration a b = some δ → ρ b ≤ ρ a + μ a b

/-- A route bound of a network is a route bound of its flight graph, and conversely. -/
theorem Network.isRouteBound_iff_toGraph {N : Network n} {μ : Loc n → Loc n → ℕ} {ρ : Loc n → ℤ} :
    N.IsRouteBound μ ρ ↔ N.toGraph.IsRouteBound μ ρ :=
  ⟨fun h => ⟨h.start, h.fly⟩, fun h => ⟨h.start, h.fly⟩⟩

/-- **Along a route.** `ρ` at the end of a route of flights from `x` is at most `ρ x` plus the
prices of its legs. -/
theorem Network.IsRouteBound.route_le {N : Network n} {μ : Loc n → Loc n → ℕ} {ρ : Loc n → ℤ}
    (hρ : N.IsRouteBound μ ρ) :
    ∀ (legs : List (Leg n t)) (x : Loc n) (τ : ℕ), IsRoute x τ legs → (∀ ℓ ∈ legs, Flies N ℓ) →
      ρ (finalLoc x legs) ≤ ρ x + ((legs.map (legPrice μ)).sum : ℤ) :=
  (Network.isRouteBound_iff_toGraph.mp hρ).route_le

/-- Every two networks on `n` cities have the same flights. -/
theorem Network.duration_isSome (N N' : Network n) (a b : Loc n) :
    (N.duration a b).isSome = (N'.duration a b).isSome := by
  cases a <;> cases b <;> rfl

/-- A route bound depends only on the flights, which every network on `n` cities shares. -/
theorem Network.IsRouteBound.of_network {N N' : Network n} {μ : Loc n → Loc n → ℕ}
    {ρ : Loc n → ℤ} (h : N'.IsRouteBound μ ρ) : N.IsRouteBound μ ρ where
  start := h.start
  fly a b δ hd := by
    have hs := N.duration_isSome N' a b
    rw [hd] at hs
    obtain ⟨δ', hδ'⟩ := Option.isSome_iff_exists.mp hs.symm
    exact h.fly a b δ' hδ'

/-! ### Proposition 3.8 -/

/-- The prices of all the legs of a feasible plan are at least `t · ρ C_G`: the legs carrying a
passenger form a route from `C_I` to `C_G`, and a leg carries one passenger. -/
theorem Feasible.route_bound_le {N : Network n} {μ : Loc n → Loc n → ℕ} {ρ : Loc n → ℤ}
    (hρ : N.IsRouteBound μ ρ) {P : Plan n t p} (hP : Feasible N P) :
    t * ρ .cg ≤ ((∑ k, ((P k).map (legPrice μ)).sum : ℕ) : ℤ) :=
  ((feasible_iff_gFeasible N P).mp hP).route_bound_le (Network.isRouteBound_iff_toGraph.mp hρ)

/-- **Proposition 3.8 (price bound).** Let `V` be a walk bound up to `M` for the weights
`q · c(b) − μ a b` and `ρ` a route bound for the prices `μ`. Every feasible plan of makespan at
most `M` satisfies `p · v + t · ρ C_G ≤ q · cost` for every `v ≤ V M C_G`. Nothing is assumed on
the central flights. -/
theorem Feasible.price_bound {N : Network n} {c : Fin n → ℕ} {q M : ℕ} {μ : Loc n → Loc n → ℕ}
    {V : ℕ → Loc n → WithTop ℤ} {ρ : Loc n → ℤ} (hV : N.IsWalkBound M (priceWeight c q μ) V)
    (hρ : N.IsRouteBound μ ρ) {v : ℤ} (hv : (v : WithTop ℤ) ≤ V M .cg) {P : Plan n t p}
    (hP : Feasible N P) (hM : planMakespan P ≤ M) :
    p * v + t * ρ .cg ≤ q * planCost c P :=
  ((feasible_iff_gFeasible N P).mp hP).price_bound (Network.isWalkBound_iff_toGraph.mp hV)
    (Network.isRouteBound_iff_toGraph.mp hρ) hv hM

/-- `⌈B / q⌉ ≤ C` when `B ≤ q · C` and `q ≥ 1`, with `⌈B / q⌉ = (B + q − 1) / q` in `ℤ`. -/
theorem int_ceil_div_le_of_le_mul {B C : ℤ} {q : ℕ} (hq : 0 < q) (h : B ≤ q * C) :
    (B + q - 1) / q ≤ C := by
  have hq' : (0 : ℤ) < q := by exact_mod_cast hq
  rw [Int.ediv_le_iff_le_mul hq']
  linarith

/-- **Proposition 3.8, `⌈·⌉` form**: for `q ≥ 1`, every feasible plan of makespan at most `M`
costs at least `⌈(p · v + t · ρ C_G) / q⌉`. -/
theorem Feasible.price_bound_ceil {N : Network n} {c : Fin n → ℕ} {q M : ℕ}
    {μ : Loc n → Loc n → ℕ} {V : ℕ → Loc n → WithTop ℤ} {ρ : Loc n → ℤ} (hq : 0 < q)
    (hV : N.IsWalkBound M (priceWeight c q μ) V) (hρ : N.IsRouteBound μ ρ) {v : ℤ}
    (hv : (v : WithTop ℤ) ≤ V M .cg) {P : Plan n t p} (hP : Feasible N P)
    (hM : planMakespan P ≤ M) :
    (p * v + t * ρ .cg + q - 1) / q ≤ planCost c P :=
  int_ceil_div_le_of_le_mul hq (hP.price_bound hV hρ hv hM)

/-- **The price bound on a flight graph, `⌈·⌉` form** (Proposition 8.16(a)): for `q ≥ 1`, every
feasible plan of `U` of makespan at most `M` costs at least `⌈(p · v + t · ρ C_G) / q⌉`. -/
theorem GFeasible.price_bound_ceil {U : FlightGraph n} {c : Fin n → ℕ} {q M : ℕ}
    {μ : Loc n → Loc n → ℕ} {V : ℕ → Loc n → WithTop ℤ} {ρ : Loc n → ℤ} (hq : 0 < q)
    (hV : U.IsWalkBound M (priceWeight c q μ) V) (hρ : U.IsRouteBound μ ρ) {v : ℤ}
    (hv : (v : WithTop ℤ) ≤ V M .cg) {P : Plan n t p} (hP : GFeasible U P)
    (hM : planMakespan P ≤ M) :
    (p * v + t * ρ .cg + q - 1) / q ≤ planCost c P :=
  int_ceil_div_le_of_le_mul hq (hP.price_bound hV hρ hv hM)

/-! ### Infeasibility -/

/-- **A plan reaches `C_G`.** If `p ≥ 1`, the walk bound at `(M, C_G)` of every walk bound is
finite as soon as a feasible plan of makespan at most `M` exists. -/
theorem Feasible.walkBound_ne_top {N : Network n} {M : ℕ} {w : Loc n → Loc n → ℤ}
    {V : ℕ → Loc n → WithTop ℤ} (hV : N.IsWalkBound M w V) (hp : 0 < p) {P : Plan n t p}
    (hP : Feasible N P) (hM : planMakespan P ≤ M) : V M .cg ≠ ⊤ :=
  ((feasible_iff_gFeasible N P).mp hP).walkBound_ne_top (Network.isWalkBound_iff_toGraph.mp hV)
    hp hM

/-- **Infeasibility from reachability.** If `p ≥ 1` and a walk bound has `V M C_G = ⊤`, every
feasible plan has makespan above `M`. -/
theorem Feasible.lt_makespan_of_top {N : Network n} {M : ℕ} {w : Loc n → Loc n → ℤ}
    {V : ℕ → Loc n → WithTop ℤ} (hV : N.IsWalkBound M w V) (htop : V M .cg = ⊤) (hp : 0 < p)
    {P : Plan n t p} (hP : Feasible N P) : M < planMakespan P :=
  ((feasible_iff_gFeasible N P).mp hP).lt_makespan_of_top (Network.isWalkBound_iff_toGraph.mp hV)
    htop hp

/-- **Infeasibility from prices (Proposition 3.8, with no landing cost).** Let `V` be a walk
bound up to `M` for the weights `−μ` and `ρ` a route bound for `μ`. If `p · v + t · ρ C_G > 0`
for some `v ≤ V M C_G`, every feasible plan has makespan above `M`. -/
theorem Feasible.lt_makespan_of_price {N : Network n} {M : ℕ} {μ : Loc n → Loc n → ℕ}
    {V : ℕ → Loc n → WithTop ℤ} {ρ : Loc n → ℤ} (hV : N.IsWalkBound M (fun a b => -(μ a b : ℤ)) V)
    (hρ : N.IsRouteBound μ ρ) {v : ℤ} (hv : (v : WithTop ℤ) ≤ V M .cg)
    (hpos : 0 < p * v + t * ρ .cg) {P : Plan n t p} (hP : Feasible N P) :
    M < planMakespan P :=
  ((feasible_iff_gFeasible N P).mp hP).lt_makespan_of_price
    (Network.isWalkBound_iff_toGraph.mp hV) (Network.isRouteBound_iff_toGraph.mp hρ) hv hpos

/-! ### Shorter flights, and the least table that (T) allows -/

/-- **Monotonicity in the durations.** If every flight of `N` is a flight of `N'` that lasts at
most as long, a walk bound of `N'` is a walk bound of `N`: a route of `N` is a route of `N'` with
the same departures and earlier arrivals, and waiting covers the difference. -/
theorem Network.IsWalkBound.mono {N N' : Network n} {M : ℕ} {w : Loc n → Loc n → ℤ}
    {V : ℕ → Loc n → WithTop ℤ}
    (hN : ∀ a b δ, N.duration a b = some δ → ∃ δ', δ' ≤ δ ∧ N'.duration a b = some δ')
    (h : N'.IsWalkBound M w V) : N.IsWalkBound M w V :=
  Network.isWalkBound_iff_toGraph.mpr
    ((Network.isWalkBound_iff_toGraph.mp h).mono (U := N.toGraph) (U' := N'.toGraph) hN)

/-- With the same hub durations and a shorter central table, every flight of `N` is a flight of
`N'` that lasts at most as long. -/
theorem Network.toGraph_le_of_dc_le {N N' : Network n} (hd : N'.d = N.d) (hdb : N'.dbar = N.dbar)
    (hdc : ∀ i j, N'.dc i j ≤ N.dc i j) :
    ∀ a b δ, N.toGraph.dur a b = some δ → ∃ δ', δ' ≤ δ ∧ N'.toGraph.dur a b = some δ' := by
  intro a b δ hδ
  cases a <;> cases b <;>
    simp only [Network.toGraph, Network.duration, Option.some.injEq, reduceCtorEq] at hδ ⊢
  all_goals first
    | exact ⟨_, by rw [← hδ, hd], rfl⟩
    | exact ⟨_, by rw [← hδ, hdb], rfl⟩
    | exact ⟨_, hδ ▸ hdc _ _, rfl⟩

/-- A walk bound of a network with the same hub durations and a shorter central table is a walk
bound. -/
theorem Network.IsWalkBound.of_dc_le {N N' : Network n} {M : ℕ} {w : Loc n → Loc n → ℤ}
    {V : ℕ → Loc n → WithTop ℤ} (hd : N'.d = N.d) (hdb : N'.dbar = N.dbar)
    (hdc : ∀ i j, N'.dc i j ≤ N.dc i j) (h : N'.IsWalkBound M w V) : N.IsWalkBound M w V :=
  h.mono (Network.toGraph_le_of_dc_le hd hdb hdc)

/-- The least central table that (T) allows: `max(|d i − d j|, |d̄ i − d̄ j|)`, with the same hub
durations. -/
def Network.triLower (N : Network n) : Network n where
  d := N.d
  dbar := N.dbar
  dc i j :=
    max (max (N.d i - N.d j) (N.d j - N.d i)) (max (N.dbar i - N.dbar j) (N.dbar j - N.dbar i))

/-- (T) holds exactly when the central table is at least `Network.triLower`. -/
theorem Network.aTriHub2_iff_triLower_le (N : Network n) :
    N.ATriHub2 ↔ ∀ i j, N.triLower.dc i j ≤ N.dc i j := by
  simp only [Network.ATriHub2, Network.ATriHub, Network.triLower, max_le_iff]
  constructor
  · rintro ⟨h₁, h₂⟩ i j
    have := h₁ i j
    have := h₂ i j
    omega
  · intro h
    refine ⟨fun i j => ?_, fun i j => ?_⟩ <;> have := h i j <;> omega

/-- The table `Network.triLower` satisfies (T). -/
theorem Network.triLower_aTriHub2 (N : Network n) : N.triLower.ATriHub2 :=
  (N.triLower.aTriHub2_iff_triLower_le).mpr fun _ _ => le_rfl

/-- **Proposition 3.8 under (T).** Walk and route bounds verified on the least table that (T)
allows bound the cost of every feasible plan of makespan at most `M`, for every central table
that satisfies (T). -/
theorem Feasible.price_bound_hub2 {N : Network n} (hT : N.ATriHub2) {c : Fin n → ℕ} {q M : ℕ}
    {μ : Loc n → Loc n → ℕ} {V : ℕ → Loc n → WithTop ℤ} {ρ : Loc n → ℤ}
    (hV : N.triLower.IsWalkBound M (priceWeight c q μ) V) (hρ : N.triLower.IsRouteBound μ ρ)
    {v : ℤ} (hv : (v : WithTop ℤ) ≤ V M .cg) {P : Plan n t p} (hP : Feasible N P)
    (hM : planMakespan P ≤ M) :
    p * v + t * ρ .cg ≤ q * planCost c P :=
  hP.price_bound (Network.IsWalkBound.of_dc_le (N := N) (N' := N.triLower) rfl rfl
    ((N.aTriHub2_iff_triLower_le).mp hT) hV) (Network.IsRouteBound.of_network (N := N) hρ) hv hM

end ZenoFront
