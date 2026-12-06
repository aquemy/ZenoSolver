/-
Copyright (c) 2026 Hother. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ZenoFront.Checker.CheckerSplit
public import ZenoFront.Bounds.GraphBound

/-!
# Certificates of fronts on flight graphs (Theorem 8.17)

A certificate of formats v1 and v2 holds hub durations and no central table, so its checkers
verify the bounds for every table under an assumption. A **certificate of a graph instance**
(`GraphCert`) holds the instance outright: the flights with their durations, the landing costs,
the numbers of passengers and planes. Its points come each with a plan, and every bound is a tree
of case splits on the landings of the cities or on the numbers of flights (`SplitTree`, Theorem
8.20; a tree with one leaf is a price bound, Proposition 3.8), verified on the graph itself:

1. every plan is simulated on the graph (`planOKDur`), with its cost and makespan;
2. the tree `fastest`, with no landing cost, at the level `M₁ − 1`, has a bound of at least `1`
   (or `M₁ = 0`): no plan is faster than the first point;
3. for every gap, its tree at the level `M_{i+1} − 1` has a bound of at least `C_i`;
4. the tree `floor`, without time (the level `none`), has a bound of at least `C_r`: no plan,
   whatever its makespan, is cheaper than the last point.

`GraphCert.check_sound`: if `check` accepts, the points are the Pareto front of the feasible
plans of the graph. Nothing is assumed on the graph (directed flights, a flight between the hubs,
flights of duration `0`), and `p ≤ t` is not needed; `1 ≤ p` is tested.

## Main results

* `ZenoFront.GraphCert`, `ZenoFront.GraphCert.graph`, `ZenoFront.GraphCert.check`.
* `ZenoFront.GraphCert.check_sound`, `ZenoFront.GraphCert.check_sound_minimal`: **Theorem 8.17**.
* `ZenoFront.GraphCert.gapBound_le`, `ZenoFront.GraphCert.le_makespan_of_fastestOK`,
  `ZenoFront.GraphCert.le_cost_of_floorOK`: the three bounds.
-/

@[expose] public section

namespace ZenoFront

/-- The flight graph of a list of flights `(from, to, duration)` (codes of `Loc.code`): the
flight from `a` to `b` is the first one listed for the pair, and there is none if the pair is not
listed. -/
def graphOfFlights (n : ℕ) (flights : List (ℕ × ℕ × ℕ)) : FlightGraph n :=
  ⟨fun a b => (flights.find? fun e => e.1 == a.code && e.2.1 == b.code).map fun e => e.2.2⟩

/-- Every flight of a graph is a flight of the graph, of the same duration. -/
theorem FlightGraph.dur_le_self {n : ℕ} (U : FlightGraph n) :
    ∀ a b δ, U.dur a b = some δ → ∃ δ', δ' ≤ δ ∧ U.dur a b = some δ' :=
  fun _ _ δ h => ⟨δ, Nat.le_refl δ, h⟩

/-- **A certificate of a graph instance**: `n` cities, `t` passengers, `p` planes, the flights
`(from, to, duration)` (locations numbered by `Loc.code`: `0` for `C_I`, `i + 1` for the city
`i`, `n + 1` for `C_G`), the landing costs `c`, the front points `(cost, makespan)` by increasing
makespan, one plan per point, and the bounds: a tree of case splits for the fastest point, one
for every gap, and one for the cost floor. -/
structure GraphCert where
  n : ℕ
  t : ℕ
  p : ℕ
  flights : List (ℕ × ℕ × ℕ)
  c : Fin n → ℕ
  front : List (ℕ × ℕ)
  plans : List (Plan n t p)
  fastest : SplitTree
  gaps : List SplitTree
  floor : SplitTree

namespace GraphCert

variable (K : GraphCert)

/-- The flight graph of the certificate. -/
def graph : FlightGraph K.n := graphOfFlights K.n K.flights

/-- The prices of a leaf, as a function of the flights. -/
def priceMu (prices : List (ℕ × ℕ × ℕ)) : Loc K.n → Loc K.n → ℕ :=
  priceOf (priceArray K.n prices)

/-- The header: at least one plane, the flights join locations of the instance, no ordered pair
is listed twice, and there is one plan per point. -/
def headerOK : Bool :=
  decide (1 ≤ K.p) && K.flights.all (fun e => decide (e.1 < K.n + 2 ∧ e.2.1 < K.n + 2)) &&
    decide ((K.flights.map fun e => (e.1, e.2.1)).Nodup) &&
    decide (K.plans.length = K.front.length)

/-- Obligation 1: every plan is feasible on the graph, with the cost and the makespan of its
point. -/
def plansOK : Bool :=
  (K.plans.zip K.front).all fun x =>
    planOKDur K.graph x.1 && decide (planCost K.c x.1 = x.2.1 ∧ planMakespan x.1 = x.2.2)

/-- The bound of a tree below a point of makespan `M`: the bound of the tree at the level
`M − 1`, in the box of all plans, on the graph (`gTreeBound`); `0` (no bound) if `M = 0`. -/
def gapBound (tree : SplitTree) (M : ℕ) : WithTop ℕ :=
  if M = 0 then 0
  else gTreeBound K.graph K.c K.t K.p (some (M - 1)) K.priceMu (LandBox.all K.n) tree

/-- Obligation 2: the first point has makespan `0`, or the tree `fastest`, with no landing cost,
has a bound of at least `1` below it. -/
def fastestOK : Bool :=
  match K.front.head? with
  | none => false
  | some x => x.2 == 0 ||
    decide ((1 : WithTop ℕ) ≤ gTreeBound K.graph (fun _ => 0) K.t K.p (some (x.2 - 1)) K.priceMu
      (LandBox.all K.n) K.fastest)

/-- Obligation 4: the tree `floor`, without time, has a bound of at least the last cost. -/
def floorOK : Bool :=
  match K.front.getLast? with
  | none => false
  | some x => decide ((x.1 : WithTop ℕ) ≤
      gTreeBound K.graph K.c K.t K.p none K.priceMu (LandBox.all K.n) K.floor)

/-- **The checker of a certificate of a graph instance.** -/
def check : Bool :=
  K.headerOK && strictlyMonotone K.front && K.plansOK && K.fastestOK &&
    gapsOK K.gapBound K.front K.gaps && K.floorOK

/-! ### The three bounds -/

/-- **The bound of a gap is a lower bound**: with one plane or more, a feasible plan of the
graph with makespan below `M` costs at least the bound of every tree below `M`. -/
theorem gapBound_le (hp : 0 < K.p) (tree : SplitTree) {P : Plan K.n K.t K.p}
    (hP : GFeasible K.graph P) {M : ℕ} (hM : planMakespan P < M) :
    K.gapBound tree M ≤ (planCost K.c P : WithTop ℕ) := by
  unfold gapBound
  split_ifs with h0
  · exact zero_le
  · exact gTreeBound_le K.graph.dur_le_self hp K.priceMu hP (fitsLevel_some.mpr (by omega)) tree _
      (inBox_all P)

/-- **No plan is faster than the first point**: with one plane or more, if `fastestOK` accepts,
every feasible plan of the graph has makespan at least that of the first point. -/
theorem le_makespan_of_fastestOK (hp : 0 < K.p) (h : K.fastestOK = true)
    {P : Plan K.n K.t K.p} (hP : GFeasible K.graph P) :
    ∀ x ∈ K.front.head?, x.2 ≤ planMakespan P := by
  intro x hx
  rw [Option.mem_def] at hx
  simp only [fastestOK, hx, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with h0 | h1
  · omega
  · by_contra hlt
    have hb := gTreeBound_le (c := fun _ => 0) K.graph.dur_le_self hp K.priceMu hP
      (fitsLevel_some.mpr (show planMakespan P ≤ x.2 - 1 by omega)) K.fastest _ (inBox_all P)
    rw [planCost_zero] at hb
    have : (1 : WithTop ℕ) ≤ ((0 : ℕ) : WithTop ℕ) := h1.trans hb
    exact absurd (WithTop.coe_le_coe.mp this) (by decide)

/-- **No plan is cheaper than the last point**: with one plane or more, if `floorOK` accepts,
every feasible plan of the graph, whatever its makespan, costs at least the last point. -/
theorem le_cost_of_floorOK (hp : 0 < K.p) (h : K.floorOK = true) {P : Plan K.n K.t K.p}
    (hP : GFeasible K.graph P) : ∀ x ∈ K.front.getLast?, x.1 ≤ planCost K.c P := by
  intro x hx
  rw [Option.mem_def] at hx
  simp only [floorOK, hx, decide_eq_true_eq] at h
  have hb := gTreeBound_le (c := K.c) K.graph.dur_le_self hp K.priceMu hP
    (fitsLevel_none (planMakespan P)) K.floor _ (inBox_all P)
  exact WithTop.coe_le_coe.mp (h.trans hb)

/-! ### Soundness -/

/-- **Theorem 8.17 (certificates of graph instances).** If `check` accepts a certificate, its
points are exactly the Pareto front of the feasible plans of its flight graph, for its landing
costs, passengers and planes. -/
theorem check_sound (h : K.check = true) :
    IsParetoFront (gAchievable K.graph K.c K.t K.p) K.front := by
  simp only [check, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hhead, hmono⟩, hplans⟩, hfast⟩, hgaps⟩, hfloor⟩ := h
  simp only [headerOK, Bool.and_eq_true, decide_eq_true_eq] at hhead
  obtain ⟨⟨⟨hp, -⟩, -⟩, hlen⟩ := hhead
  simp only [plansOK, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hplans
  refine ⟨fun x hx => ?_, fun y hy => ?_, ?_⟩
  · -- 1. Every point is achieved by its plan.
    obtain ⟨P, hPx⟩ := exists_mem_zip_of_mem hlen hx
    obtain ⟨hok, hcost, hmk⟩ := hplans _ hPx
    exact ⟨P, gFeasible_of_planOKDur hok, Prod.ext hcost hmk⟩
  · -- 2–4. Every feasible plan is weakly dominated.
    obtain ⟨P, hP, rfl⟩ := hy
    exact exists_le_of_gapsOK K.gapBound _ K.front K.gaps
      (fun g _ M hM => K.gapBound_le hp g hP hM) hgaps (K.le_makespan_of_fastestOK hp hfast hP)
      (K.le_cost_of_floorOK hp hfloor hP)
  · -- The points are pairwise incomparable.
    refine (pairwise_of_strictlyMonotone hmono).imp fun {a b} hab => ⟨fun hle => ?_, fun hle => ?_⟩
    · exact absurd (Prod.le_def.mp hle).1 (not_le.mpr hab.2)
    · exact absurd (Prod.le_def.mp hle).2 (not_le.mpr hab.1)

/-- **Theorem 8.17, minimal-elements form.** -/
theorem check_sound_minimal (h : K.check = true) (x : ℕ × ℕ) :
    x ∈ K.front ↔ Minimal (· ∈ gAchievable K.graph K.c K.t K.p) x :=
  (K.check_sound h).mem_iff_minimal x

end GraphCert

end ZenoFront
