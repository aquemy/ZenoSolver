/-
Copyright (c) 2026 Hother. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ZenoFront.Bounds.PriceBound

/-!
# Checking the price bound (Proposition 3.8) in a certificate

A certificate that uses the price bound states a level `M`, a denominator `q` and prices `μ` on
the flights. It holds no central table, so the checker works on the least central table that the
hub triangles (T) allow, `Network.triLower`, which the hub durations determine.

The walk bound `V` and the route bound `ρ` are computed by dynamic programming (`walkTable`:
over the times `0, …, M`, waiting, the flights of positive duration, then `n + 2` rounds of
Bellman–Ford over the flights of duration `0` inside each time; `routeTable`: `n + 2` rounds of
Bellman–Ford). The programs are **not** proved correct: their output is checked, one inequality at
a time, by Boolean functions (`walkBoundOK`, `routeBoundOK`) that are proved to imply `Network.IsWalkBound`
and `Network.IsRouteBound` (`walkBoundOK_spec`, `routeBoundOK_spec`). A table that fails a check (for
instance when a cycle of flights of duration `0` has negative weight) makes the use rejected.

The checks and the programs are written for a flight graph (`gWalkBoundOK`, `gRouteBoundOK`,
`gWalkTable`, `gRouteTable`), with one more check and one more program for the walk bounds without
time (`gFreeBoundOK`, `gPotTable`); those of a network are their values on `Network.toGraph`. The
programs are folds over lists, which the kernel evaluates.

Where the bound holds is a property of the network, `Network.PriceBounded`: walk and route bounds
of the least table that (T) allows bound the cost of every feasible plan. It holds under (T)
(`Network.ATriHub2.priceBounded`, Proposition 3.8 through `Feasible.price_bound_hub2`) and under
schedulable domination (`SchedDominated.priceBounded`): a feasible plan is then dominated by a
valid scheduled configuration, whose template plan flies hub flights only and is a plan of the
least table.

## Main results

* `ZenoFront.Network.PriceBounded`, `ZenoFront.Network.ATriHub2.priceBounded`,
  `ZenoFront.SchedDominated.priceBounded`: the networks on which the checked bounds hold.
* `ZenoFront.walkBoundOK_spec`, `ZenoFront.routeBoundOK_spec`: the checks imply the hypotheses of
  Proposition 3.8.
* `ZenoFront.priceCostBound_le`: the cost bound of a use (`⌈(p V(M, C_G) + t ρ(C_G)) / q⌉`, or
  `⊤` when `V(M, C_G) = ⊤`) is at most the cost of every feasible plan of makespan at most `M`.
* `ZenoFront.lt_makespan_of_priceFastOK`: an accepted infeasibility use (weights `−μ`) shows that
  every feasible plan has makespan above `M`.
-/

@[expose] public section

namespace ZenoFront

open Finset

variable {n t p : ℕ}

/-! ### Where the checked bounds hold -/

/-- **The price bound of the least table holds on `N`.** For all costs, denominators, levels and
prices, walk and route bounds of `N.triLower`, the least central table that (T) allows with the
hub durations of `N`, bound the cost of every feasible plan of `N` of makespan at most the level,
as in Proposition 3.8. -/
def Network.PriceBounded (N : Network n) (t p : ℕ) : Prop :=
  ∀ (c : Fin n → ℕ) (q M : ℕ) (μ : Loc n → Loc n → ℕ) (V : ℕ → Loc n → WithTop ℤ)
    (ρ : Loc n → ℤ), N.triLower.IsWalkBound M (priceWeight c q μ) V →
    N.triLower.IsRouteBound μ ρ → ∀ v : ℤ, (v : WithTop ℤ) ≤ V M .cg →
    ∀ P : Plan n t p, Feasible N P → planMakespan P ≤ M → p * v + t * ρ .cg ≤ q * planCost c P

/-- Under (T), the price bound of the least table holds (Proposition 3.8,
`Feasible.price_bound_hub2`). -/
theorem Network.ATriHub2.priceBounded {N : Network n} (hT : N.ATriHub2) : N.PriceBounded t p :=
  fun _ _ _ _ _ _ hV hρ _ hv _ hP hM => hP.price_bound_hub2 hT hV hρ hv hM

/-- Under schedulable domination, the price bound of the least table holds: a feasible plan is
dominated by a valid scheduled configuration, whose template plan (Lemma 5.5) flies hub flights
only, so it is a feasible plan of the least table, with no larger cost and makespan. -/
theorem SchedDominated.priceBounded {N : Network n} (hD : SchedDominated N t p) :
    N.PriceBounded t p := by
  intro c q M μ V ρ hV hρ v hv P hP hM
  obtain ⟨S, hS, hsize, -, hcost, htmpl⟩ := hD hP
  obtain ⟨P', hP', -, hc', hm'⟩ := Sched.exists_plan (N := N.triLower) (t := t) hS hsize
  have hM' : planMakespan P' ≤ M := by
    rw [hm']
    exact htmpl.trans hM
  have h := hP'.price_bound hV hρ hv hM'
  have hle : (planCost c P' : ℤ) ≤ planCost c P := by
    rw [hc' c]
    exact_mod_cast hcost c
  calc (p : ℤ) * v + t * ρ .cg ≤ q * planCost c P' := h
    _ ≤ q * planCost c P := by gcongr

/-! ### The checks -/

/-- The number of a location in a certificate: `0` for `C_I`, `i + 1` for city `i` (`0`-based),
`n + 1` for `C_G`. -/
def Loc.code : Loc n → ℕ
  | .ci => 0
  | .city i => i.val + 1
  | .cg => n + 1

/-- An element of `Option ℤ` read in `WithTop ℤ`, `none` being `⊤`. -/
def optTop : Option ℤ → WithTop ℤ
  | some v => (v : WithTop ℤ)
  | none => ⊤

/-- `≤` in `WithTop ℤ`, decided on `Option ℤ`. -/
def leTop : Option ℤ → Option ℤ → Bool
  | _, none => true
  | none, some _ => false
  | some a, some b => decide (a ≤ b)

theorem leTop_iff (x y : Option ℤ) : leTop x y = true ↔ optTop x ≤ optTop y := by
  cases x <;> cases y <;> simp [leTop, optTop]

/-- Adding a weight to an element of `Option ℤ`, `none` absorbing. -/
def addW : Option ℤ → ℤ → Option ℤ
  | some v, w => some (v + w)
  | none, _ => none

theorem optTop_addW (x : Option ℤ) (w : ℤ) : optTop (addW x w) = optTop x + (w : WithTop ℤ) := by
  cases x <;> simp [addW, optTop, ← WithTop.coe_add]

/-- **The inequalities of a walk bound of a flight graph**, checked one by one: `V 0 C_I ≤ 0`,
waiting at every location before `M`, and every flight `a → b` of duration `δ` leaving at a time
`τ` with `τ + δ ≤ M`. `V` takes values in `Option ℤ`, `none` for `⊤`. -/
def gWalkBoundOK (U : FlightGraph n) (M : ℕ) (w : Loc n → Loc n → ℤ) (V : ℕ → Loc n → Option ℤ) :
    Bool :=
  leTop (V 0 .ci) (some 0) &&
    (List.range M).all (fun τ => (allLocs n).all fun x => leTop (V (τ + 1) x) (V τ x)) &&
    (allLocs n).all fun a => (allLocs n).all fun b =>
      match U.dur a b with
      | none => true
      | some δ =>
        let wab := w a b
        (List.range (M + 1 - δ)).all fun τ => leTop (V (τ + δ) b) (addW (V τ a) wab)

/-- `gWalkBoundOK` implies the hypotheses of a walk bound of the flight graph. -/
theorem gWalkBoundOK_spec {U : FlightGraph n} {M : ℕ} {w : Loc n → Loc n → ℤ}
    {V : ℕ → Loc n → Option ℤ} (h : gWalkBoundOK U M w V = true) :
    U.IsWalkBound M w fun τ x => optTop (V τ x) := by
  simp only [gWalkBoundOK, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨h0, hwait⟩, hfly⟩ := h
  refine ⟨?_, fun τ x hτ => (leTop_iff _ _).mp (hwait τ hτ x (mem_allLocs x)), ?_⟩
  · have := (leTop_iff _ _).mp h0
    simpa [optTop] using this
  · intro a b δ τ hd hτ
    have hab := hfly a (mem_allLocs a) b (mem_allLocs b)
    simp only [hd, List.all_eq_true, List.mem_range] at hab
    have := (leTop_iff _ _).mp (hab τ (by omega))
    rwa [optTop_addW] at this

/-- **The inequalities of a walk bound**, checked one by one on the flights of a network
(`gWalkBoundOK` on its flight graph). -/
def walkBoundOK (N : Network n) (M : ℕ) (w : Loc n → Loc n → ℤ) (V : ℕ → Loc n → Option ℤ) : Bool :=
  gWalkBoundOK N.toGraph M w V

/-- `walkBoundOK` implies the hypotheses of a walk bound. -/
theorem walkBoundOK_spec {N : Network n} {M : ℕ} {w : Loc n → Loc n → ℤ}
    {V : ℕ → Loc n → Option ℤ} (h : walkBoundOK N M w V = true) :
    N.IsWalkBound M w fun τ x => optTop (V τ x) :=
  Network.isWalkBound_iff_toGraph.mpr (gWalkBoundOK_spec h)

/-- **The inequalities of a walk bound without time** (`FlightGraph.IsFreeWalkBound`), checked
one by one: `V C_I ≤ 0` and every flight. -/
def gFreeBoundOK (U : FlightGraph n) (w : Loc n → Loc n → ℤ) (V : Loc n → Option ℤ) : Bool :=
  leTop (V .ci) (some 0) &&
    (allLocs n).all fun a => (allLocs n).all fun b =>
      match U.dur a b with
      | none => true
      | some _ => leTop (V b) (addW (V a) (w a b))

/-- `gFreeBoundOK` implies the hypotheses of a walk bound without time. -/
theorem gFreeBoundOK_spec {U : FlightGraph n} {w : Loc n → Loc n → ℤ} {V : Loc n → Option ℤ}
    (h : gFreeBoundOK U w V = true) : U.IsFreeWalkBound w fun x => optTop (V x) := by
  simp only [gFreeBoundOK, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨h0, hfly⟩ := h
  refine ⟨?_, fun a b δ hd => ?_⟩
  · have := (leTop_iff _ _).mp h0
    simpa [optTop] using this
  · have hab := hfly a (mem_allLocs a) b (mem_allLocs b)
    simp only [hd] at hab
    have := (leTop_iff _ _).mp hab
    rwa [optTop_addW] at this

/-- **The inequalities of a route bound of a flight graph**, checked one by one: `ρ C_I ≤ 0` and
every flight. -/
def gRouteBoundOK (U : FlightGraph n) (μ : Loc n → Loc n → ℕ) (ρ : Loc n → ℤ) : Bool :=
  decide (ρ .ci ≤ 0) && (allLocs n).all fun a => (allLocs n).all fun b =>
    match U.dur a b with
    | none => true
    | some _ => decide (ρ b ≤ ρ a + μ a b)

/-- `gRouteBoundOK` implies the hypotheses of a route bound of the flight graph. -/
theorem gRouteBoundOK_spec {U : FlightGraph n} {μ : Loc n → Loc n → ℕ} {ρ : Loc n → ℤ}
    (h : gRouteBoundOK U μ ρ = true) : U.IsRouteBound μ ρ := by
  simp only [gRouteBoundOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  refine ⟨h.1, fun a b δ hd => ?_⟩
  have hab := h.2 a (mem_allLocs a) b (mem_allLocs b)
  simpa [hd] using hab

/-- **The inequalities of a route bound**, checked one by one on the flights of a network
(`gRouteBoundOK` on its flight graph). -/
def routeBoundOK (N : Network n) (μ : Loc n → Loc n → ℕ) (ρ : Loc n → ℤ) : Bool :=
  gRouteBoundOK N.toGraph μ ρ

/-- `routeBoundOK` implies the hypotheses of a route bound. -/
theorem routeBoundOK_spec {N : Network n} {μ : Loc n → Loc n → ℕ} {ρ : Loc n → ℤ}
    (h : routeBoundOK N μ ρ = true) : N.IsRouteBound μ ρ :=
  Network.isRouteBound_iff_toGraph.mpr (gRouteBoundOK_spec h)

/-! ### The dynamic programs (untrusted) -/

/-- The flights of a flight graph with their weights, as `(code a, code b, δ, w a b)`. -/
def gFlightList (U : FlightGraph n) (w : Loc n → Loc n → ℤ) : List (ℕ × ℕ × ℕ × ℤ) :=
  (allLocs n).flatMap fun a => (allLocs n).filterMap fun b =>
    (U.dur a b).map fun δ => (a.code, b.code, δ, w a b)

/-- The flights of `N` with their weights, as `(code a, code b, δ, w a b)`. -/
def flightList (N : Network n) (w : Loc n → Loc n → ℤ) : List (ℕ × ℕ × ℕ × ℤ) :=
  gFlightList N.toGraph w

/-- `row[b] := min(row[b], v + wt)`, `none` standing for `⊤`. -/
def relaxCell (row : Array (Option ℤ)) (b : ℕ) (v : Option ℤ) (wt : ℤ) : Array (Option ℤ) :=
  match v with
  | none => row
  | some x =>
    match row.getD b none with
    | some y => if x + wt < y then row.set! b (some (x + wt)) else row
    | none => row.set! b (some (x + wt))

/-- The walk bound of a flight graph by dynamic programming over the times `0, …, M`: row `τ`
starts from row `τ − 1` (waiting), takes the flights of positive duration that arrive at `τ`, then
`n + 2` rounds of the flights of duration `0`. Indexed by `Loc.code`; `none` is `⊤`. Not proved
correct: `gWalkBoundOK` checks its output. It is written with folds over lists, which the kernel
evaluates (`decide +kernel` on a certificate). -/
def gWalkTable (U : FlightGraph n) (M : ℕ) (w : Loc n → Loc n → ℤ) : Array (Array (Option ℤ)) :=
  let L := n + 2
  let fl := gFlightList U w
  let pos := fl.filter fun f => 0 < f.2.2.1
  let zero := fl.filter fun f => f.2.2.1 = 0
  (List.range (M + 1)).foldl (fun tbl τ =>
    let row₀ : Array (Option ℤ) :=
      if τ = 0 then (Array.replicate L none).set! 0 (some 0) else tbl.getD (τ - 1) #[]
    let row₁ := pos.foldl (fun row f =>
      if f.2.2.1 ≤ τ then
        relaxCell row f.2.1 ((tbl.getD (τ - f.2.2.1) #[]).getD f.1 none) f.2.2.2
      else row) row₀
    let row₂ := (List.range L).foldl (fun row _ =>
      zero.foldl (fun row f => relaxCell row f.2.1 (row.getD f.1 none) f.2.2.2) row) row₁
    tbl.push row₂) #[]

/-- The walk bound of a network by dynamic programming (`gWalkTable` on its flight graph). Not
proved correct: `walkBoundOK` checks its output. -/
def walkTable (N : Network n) (M : ℕ) (w : Loc n → Loc n → ℤ) : Array (Array (Option ℤ)) :=
  gWalkTable N.toGraph M w

/-- `n + 2` rounds of Bellman–Ford from `C_I` over the flights of a flight graph, for integer
weights, indexed by `Loc.code`; `none` is `⊤`. It is the program of the route bound (weights: the
prices) and of the walk bound without time. Not proved correct: `gRouteBoundOK` and
`gFreeBoundOK` check its output. -/
def gPotTable (U : FlightGraph n) (w : Loc n → Loc n → ℤ) : Array (Option ℤ) :=
  let L := n + 2
  let fl := gFlightList U w
  (List.range L).foldl (fun row _ =>
    fl.foldl (fun row f => relaxCell row f.2.1 (row.getD f.1 none) f.2.2.2) row)
    ((Array.replicate L none).set! 0 (some 0))

/-- The largest value of a table of `gPotTable` (`0` if it has none, or only negative ones). -/
def potMax (arr : Array (Option ℤ)) : ℤ := arr.foldl (fun m v => max m (v.getD 0)) 0

/-- The route bound of a flight graph by `n + 2` rounds of Bellman–Ford from `C_I`, indexed by
`Loc.code`. Not proved correct: `gRouteBoundOK` checks its output. -/
def gRouteTable (U : FlightGraph n) (μ : Loc n → Loc n → ℕ) : Array (Option ℤ) :=
  gPotTable U fun a b => (μ a b : ℤ)

/-- The route bound by `n + 2` rounds of Bellman–Ford from `C_I`, indexed by `Loc.code`. Not
proved correct: `routeBoundOK` checks its output. -/
def routeTable (N : Network n) (μ : Loc n → Loc n → ℕ) : Array (Option ℤ) :=
  gRouteTable N.toGraph μ

/-- The prices of a certificate's list `(from, to, price)` (codes of `Loc.code`), as an array
indexed by `from · (n + 2) + to`; a pair not listed has price `0`. -/
def priceArray (n : ℕ) (prices : List (ℕ × ℕ × ℕ)) : Array ℕ :=
  prices.foldl (fun arr e => if e.1 < n + 2 ∧ e.2.1 < n + 2 then
    arr.set! (e.1 * (n + 2) + e.2.1) e.2.2 else arr) (Array.replicate ((n + 2) * (n + 2)) 0)

/-- The price of the flight `a → b` in a price array. -/
def priceOf (arr : Array ℕ) (a b : Loc n) : ℕ := arr.getD (a.code * (n + 2) + b.code) 0

/-- One use of the price bound: the walk and route bounds of the dynamic programs, and whether
they pass the checks. -/
structure PriceRun (n : ℕ) where
  V : ℕ → Loc n → Option ℤ
  ρ : Loc n → ℤ
  ok : Bool

/-- Runs the dynamic programs on `N` for the weights `q · c(b) − μ a b` up to `M`, and checks
their output. A location the route program does not reach gets `0`. -/
def priceRun (N : Network n) (c : Fin n → ℕ) (q M : ℕ) (μ : Loc n → Loc n → ℕ) : PriceRun n :=
  let tbl := walkTable N M (priceWeight c q μ)
  let arr := routeTable N μ
  let V : ℕ → Loc n → Option ℤ := fun τ x => (tbl.getD τ #[]).getD x.code none
  let ρ : Loc n → ℤ := fun x => (arr.getD x.code none).getD 0
  ⟨V, ρ, walkBoundOK N M (priceWeight c q μ) V && routeBoundOK N μ ρ⟩

/-- An accepted run gives a walk bound and a route bound. -/
theorem priceRun_spec {N : Network n} {c : Fin n → ℕ} {q M : ℕ} {μ : Loc n → Loc n → ℕ}
    (h : (priceRun N c q M μ).ok = true) :
    N.IsWalkBound M (priceWeight c q μ) (fun τ x => optTop ((priceRun N c q M μ).V τ x)) ∧
      N.IsRouteBound μ (priceRun N c q M μ).ρ := by
  simp only [priceRun] at h ⊢
  rw [Bool.and_eq_true] at h
  exact ⟨walkBoundOK_spec h.1, routeBoundOK_spec h.2⟩

/-! ### The two uses -/

/-- **The cost bound of a use** on `N` (the checker passes the least table that (T) allows):
`⌈(p · V(M, C_G) + t · ρ(C_G)) / q⌉` (as a natural number, `0` if negative), or `⊤` when
`V(M, C_G) = ⊤`; `0` (no bound) if `q = 0` or the checks fail. -/
def priceCostBound (N : Network n) (c : Fin n → ℕ) (t p q M : ℕ) (μ : Loc n → Loc n → ℕ) :
    WithTop ℕ :=
  let r := priceRun N c q M μ
  if decide (0 < q) && r.ok then
    match r.V M .cg with
    | none => ⊤
    | some v => (((p * v + t * r.ρ .cg + q - 1) / q).toNat : WithTop ℕ)
  else 0

/-- With `p ≥ 1`, a bound that holds for every integer below `⊤` rules out every plan. -/
theorem not_forall_le_of_top {p t q : ℕ} {r C : ℤ} (hp : 0 < p)
    (h : ∀ v : ℤ, (p : ℤ) * v + t * r ≤ q * C) : False := by
  have hp' : (1 : ℤ) ≤ p := by exact_mod_cast hp
  set K := (q : ℤ) * C - t * r
  have hv := h (max K 0 + 1)
  have h0 : (0 : ℤ) ≤ max K 0 := le_max_right _ _
  have hK : K ≤ max K 0 := le_max_left _ _
  nlinarith

/-- **The cost bound of a use is a lower bound**: on a network where the price bound of the least
table holds, every feasible plan of makespan at most `M` costs at least the bound computed on the
least table. -/
theorem priceCostBound_le {N : Network n} (hN : N.PriceBounded t p) (hp : 0 < p)
    {c : Fin n → ℕ} {q M : ℕ} {μ : Loc n → Loc n → ℕ} {P : Plan n t p} (hP : Feasible N P)
    (hM : planMakespan P ≤ M) :
    priceCostBound N.triLower c t p q M μ ≤ (planCost c P : WithTop ℕ) := by
  unfold priceCostBound
  dsimp only
  split_ifs with hok
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨hq, hok⟩ := hok
    obtain ⟨hV, hρ⟩ := priceRun_spec hok
    split
    · rename_i hnone
      exfalso
      refine not_forall_le_of_top (t := t) (q := q) (r := (priceRun N.triLower c q M μ).ρ .cg)
        (C := planCost c P) hp fun v => ?_
      exact hN c q M μ _ _ hV hρ v (by simp [hnone, optTop]) P hP hM
    · rename_i v hv
      have hb := hN c q M μ _ _ hV hρ v (by simp [hv, optTop]) P hP hM
      have hc := int_ceil_div_le_of_le_mul hq hb
      exact WithTop.coe_le_coe.mpr (Int.toNat_le.mpr hc)
  · exact zero_le

/-- **The infeasibility check of a use** on `N` (the least table that (T) allows): `q ≥ 1`, the
checks pass for the weights `−μ` (no landing cost), and `V(M, C_G) = ⊤` or
`p · V(M, C_G) + t · ρ(C_G) > 0`. -/
def priceFastOK (N : Network n) (t p q M : ℕ) (μ : Loc n → Loc n → ℕ) : Bool :=
  let r := priceRun N (fun _ => 0) q M μ
  decide (0 < q) && r.ok &&
    match r.V M .cg with
    | none => true
    | some v => decide (0 < p * v + t * r.ρ .cg)

/-- With no landing cost, every plan costs `0`. -/
theorem planCost_zero (P : Plan n t p) : planCost (fun _ => 0) P = 0 := by
  have : landCost (n := n) (t := t) (fun _ => 0) = fun _ => 0 := funext fun ℓ => by
    unfold landCost
    split <;> rfl
  simp [planCost, this]

/-- **An accepted infeasibility check rules out every plan of makespan at most `M`**, on a
network where the price bound of the least table holds. -/
theorem lt_makespan_of_priceFastOK {N : Network n} (hN : N.PriceBounded t p) (hp : 0 < p)
    {q M : ℕ} {μ : Loc n → Loc n → ℕ} (h : priceFastOK N.triLower t p q M μ = true)
    {P : Plan n t p} (hP : Feasible N P) : M < planMakespan P := by
  by_contra hlt
  push Not at hlt
  unfold priceFastOK at h
  dsimp only at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨_, hok⟩, hpos⟩ := h
  obtain ⟨hV, hρ⟩ := priceRun_spec hok
  have key : ∀ v : ℤ, ((v : WithTop ℤ) ≤ optTop ((priceRun N.triLower (fun _ => 0) q M μ).V M .cg)) →
      (p : ℤ) * v + t * (priceRun N.triLower (fun _ => 0) q M μ).ρ .cg ≤ 0 := by
    intro v hv
    have := hN (fun _ => 0) q M μ _ _ hV hρ v hv P hP hlt
    rwa [planCost_zero, Nat.cast_zero, mul_zero] at this
  revert hpos
  split
  · rename_i hnone
    intro _
    refine not_forall_le_of_top (t := t) (q := 0)
      (r := (priceRun N.triLower (fun _ => 0) q M μ).ρ .cg) (C := 0) hp fun v => ?_
    simpa using key v (by simp [hnone, optTop])
  · rename_i v hv
    intro hpos
    have := key v (by simp [hv, optTop])
    simp only [decide_eq_true_eq] at hpos
    omega

end ZenoFront
