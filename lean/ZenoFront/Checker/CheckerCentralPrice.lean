/-
Copyright (c) 2026 Hother. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ZenoFront.Checker.CheckerCentral

/-!
# The price bound on the listed central flights (Theorem 8.13)

The kind `price` of a certificate is verified on the least central table that the hub triangles
(T) allow (`Cert2.priceNet`), so its bound holds for every table under (T) and ignores how long
the central flights of the instance really last. A certificate that lists central flights (a
`CentralCert`) states something about the tables that agree with its entries only, so its price
bounds may use the entries: the kind `price-central` (`Kind2.priceCentral`) is the price bound of
Proposition 3.8 verified on the **table of the certificate**, `CentralCert.table`: the listed
duration for a listed pair of cities, and the least duration that (T) allows for the others.

* `ZenoFront.Network.PriceBoundedBy`: walk and route bounds of a network `N'` bound the cost of
  every feasible plan of `N`. It holds when `N'` has the hub durations of `N` and a central table
  that is nowhere longer (`Network.PriceBoundedBy.of_dc_le`, Proposition 3.8(b)), and under
  schedulable domination whatever the central table of `N'` (`SchedDominated.priceBoundedBy`).
* `ZenoFront.CentralCert.table_le_of_agrees`: a table that agrees with the entries and satisfies
  (T) is nowhere below the table of the certificate.
* `ZenoFront.CentralCert.checkPrice`: the obligations of `CentralCert.check`, with one more kind
  of bound, `price-central`, computed and checked on `CentralCert.priceNet`.
* `ZenoFront.CentralCert.checkPrice_sound_listed` (**Theorem 8.13**): if `checkPrice` accepts,
  the points are the Pareto front of the feasible plans for every table that agrees with the
  listed entries and satisfies the listed assumptions: the statement of Theorem 8.12.
* `ZenoFront.CentralCert.priceCentral_of_checkPrice`,
  `ZenoFront.CentralCert.fastest_priceCentral_of_checkPrice`: a certificate that uses the kind
  lists `T` or `T+AL`.
* `ZenoFront.CentralCert.exists_table_of_checkPrice`: such a table exists.
* `ZenoFront.CentralCert.checkPrice_eq_check`: on a certificate without the kind, `checkPrice` is
  `check`.

`Cert2.check` and `CentralCert.check` are unchanged, and give the kind no bound: `zeno-check` runs
`checkPrice` on a certificate that lists central flights and uses the kind, and the checkers of
Theorems 8.2 to 8.12 on the others, as before.
-/

@[expose] public section

namespace ZenoFront

variable {n t p : ℕ}

/-! ### Where the bounds of another network hold -/

/-- **The price bound of `N'` holds on `N`.** For all costs, denominators, levels and prices,
walk and route bounds of `N'` bound the cost of every feasible plan of `N` of makespan at most
the level, as in Proposition 3.8. `Network.PriceBounded N` is the case `N' = N.triLower`. -/
def Network.PriceBoundedBy (N' N : Network n) (t p : ℕ) : Prop :=
  ∀ (c : Fin n → ℕ) (q M : ℕ) (μ : Loc n → Loc n → ℕ) (V : ℕ → Loc n → WithTop ℤ)
    (ρ : Loc n → ℤ), N'.IsWalkBound M (priceWeight c q μ) V →
    N'.IsRouteBound μ ρ → ∀ v : ℤ, (v : WithTop ℤ) ≤ V M .cg →
    ∀ P : Plan n t p, Feasible N P → planMakespan P ≤ M → p * v + t * ρ .cg ≤ q * planCost c P

theorem Network.priceBounded_iff (N : Network n) :
    N.PriceBounded t p ↔ N.triLower.PriceBoundedBy N t p := Iff.rfl

/-- **Proposition 3.8(b).** If `N'` has the hub durations of `N` and a central table that is
nowhere longer, walk and route bounds of `N'` bound the plans of `N`. -/
theorem Network.PriceBoundedBy.of_dc_le {N N' : Network n} (hd : N'.d = N.d)
    (hdb : N'.dbar = N.dbar) (hdc : ∀ i j, N'.dc i j ≤ N.dc i j) : N'.PriceBoundedBy N t p :=
  fun _ _ _ _ _ _ hV hρ _ hv _ hP hM =>
    hP.price_bound (Network.IsWalkBound.of_dc_le hd hdb hdc hV)
      (Network.IsRouteBound.of_network (N := N) hρ) hv hM

/-- Under schedulable domination, the price bound of every network with the same hub durations
holds: a feasible plan is dominated by a valid scheduled configuration, whose template plan
(Lemma 5.5) flies hub flights only, so it is a feasible plan of that network, with no larger cost
and makespan. -/
theorem SchedDominated.priceBoundedBy {N N' : Network n} (hD : SchedDominated N t p)
    (hd : N'.d = N.d) (hdb : N'.dbar = N.dbar) : N'.PriceBoundedBy N t p := by
  intro c q M μ V ρ hV hρ v hv P hP hM
  obtain ⟨S, hS, hsize, -, hcost, htmpl⟩ := hD hP
  obtain ⟨P', hP', -, hc', hm'⟩ := Sched.exists_plan (N := N') (t := t) hS hsize
  have hM' : planMakespan P' ≤ M := by
    rw [hm', hd, hdb]
    exact htmpl.trans hM
  have h := hP'.price_bound hV hρ hv hM'
  have hle : (planCost c P' : ℤ) ≤ planCost c P := by
    rw [hc' c]
    exact_mod_cast hcost c
  calc (p : ℤ) * v + t * ρ .cg ≤ q * planCost c P' := h
    _ ≤ q * planCost c P := by gcongr

/-- **The cost bound of a use on `N'` is a lower bound on `N`**, when the price bound of `N'`
holds on `N`: every feasible plan of `N` of makespan at most `M` costs at least the bound computed
on `N'`. -/
theorem priceCostBound_le_of_boundedBy {N N' : Network n} (hN : N'.PriceBoundedBy N t p)
    (hp : 0 < p) {c : Fin n → ℕ} {q M : ℕ} {μ : Loc n → Loc n → ℕ} {P : Plan n t p}
    (hP : Feasible N P) (hM : planMakespan P ≤ M) :
    priceCostBound N' c t p q M μ ≤ (planCost c P : WithTop ℕ) := by
  unfold priceCostBound
  dsimp only
  split_ifs with hok
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨hq, hok⟩ := hok
    obtain ⟨hV, hρ⟩ := priceRun_spec hok
    split
    · rename_i hnone
      exfalso
      refine not_forall_le_of_top (t := t) (q := q) (r := (priceRun N' c q M μ).ρ .cg)
        (C := planCost c P) hp fun v => ?_
      exact hN c q M μ _ _ hV hρ v (by simp [hnone, optTop]) P hP hM
    · rename_i v hv
      have hb := hN c q M μ _ _ hV hρ v (by simp [hv, optTop]) P hP hM
      have hc := int_ceil_div_le_of_le_mul hq hb
      exact WithTop.coe_le_coe.mpr (Int.toNat_le.mpr hc)
  · exact zero_le

/-- **An accepted infeasibility check on `N'` rules out every plan of `N` of makespan at most
`M`**, when the price bound of `N'` holds on `N`. -/
theorem lt_makespan_of_priceFastOK_of_boundedBy {N N' : Network n}
    (hN : N'.PriceBoundedBy N t p) (hp : 0 < p) {q M : ℕ} {μ : Loc n → Loc n → ℕ}
    (h : priceFastOK N' t p q M μ = true) {P : Plan n t p} (hP : Feasible N P) :
    M < planMakespan P := by
  by_contra hlt
  push Not at hlt
  unfold priceFastOK at h
  dsimp only at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨_, hok⟩, hpos⟩ := h
  obtain ⟨hV, hρ⟩ := priceRun_spec hok
  have key : ∀ v : ℤ, ((v : WithTop ℤ) ≤ optTop ((priceRun N' (fun _ => 0) q M μ).V M .cg)) →
      (p : ℤ) * v + t * (priceRun N' (fun _ => 0) q M μ).ρ .cg ≤ 0 := by
    intro v hv
    have := hN (fun _ => 0) q M μ _ _ hV hρ v hv P hP hlt
    rwa [planCost_zero, Nat.cast_zero, mul_zero] at this
  revert hpos
  split
  · rename_i hnone
    intro _
    refine not_forall_le_of_top (t := t) (q := 0)
      (r := (priceRun N' (fun _ => 0) q M μ).ρ .cg) (C := 0) hp fun v => ?_
    simpa using key v (by simp [hnone, optTop])
  · rename_i v hv
    intro hpos
    have := key v (by simp [hv, optTop])
    simp only [decide_eq_true_eq] at hpos
    omega

/-- Whether a kind is `price-central`. -/
def Kind2.isPriceCentral : Kind2 → Bool
  | .priceCentral .. => true
  | _ => false

/-- `gapsOK` reads its bounds at the listed kinds only. -/
theorem gapsOK_congr {κ : Type} {bound bound' : κ → ℕ → WithTop ℕ} :
    ∀ (F : List (ℕ × ℕ)) (gs : List κ), (∀ g ∈ gs, bound g = bound' g) →
      gapsOK bound F gs = gapsOK bound' F gs
  | [], _, _ => by simp [gapsOK]
  | [_], [], _ => by simp [gapsOK]
  | [_], _ :: _, _ => by simp [gapsOK]
  | _ :: _ :: _, [], _ => by simp [gapsOK]
  | x :: z :: rest, g :: gs, h => by
    simp only [gapsOK]
    rw [h g List.mem_cons_self,
      gapsOK_congr (z :: rest) gs fun g' hg' => h g' (List.mem_cons_of_mem _ hg')]

namespace CentralCert

variable (K : CentralCert)

/-! ### The table of the certificate, and the tables that agree with it -/

/-- The network on which the `price-central` bounds are computed and checked: the certificate's
hub durations, and its table of central flights (`table`): the listed duration for a listed pair
of cities, the least duration that (T) allows for the others. -/
def priceNet : Network K.base.n := K.base.network K.table

/-- **A table that agrees with the entries and satisfies (T) is nowhere below the table of the
certificate**: equal on the listed pairs, and at least the least table that (T) allows on the
others. -/
theorem table_le_of_agrees {dc : Fin K.base.n → Fin K.base.n → ℕ}
    (hag : CentralAgrees dc K.central) (hT : (K.base.network dc).ATriHub2) (i j : Fin K.base.n) :
    K.table i j ≤ dc i j := by
  cases hl : centralLookup K.central i j with
  | some δ =>
    simp only [table, hl]
    exact (hag.of_lookup hl).ge
  | none =>
    simp only [table, hl]
    have h1 := hT.1 i j
    have h2 := hT.2 i j
    simp only [Cert2.network] at h1 h2
    omega

/-- **The price bound of the certificate's table holds** on every table that agrees with the
entries and satisfies (T) (Proposition 3.8(b)). -/
theorem priceBoundedBy_of_agrees {dc : Fin K.base.n → Fin K.base.n → ℕ}
    (hag : CentralAgrees dc K.central) (hT : (K.base.network dc).ATriHub2) :
    K.priceNet.PriceBoundedBy (K.base.network dc) K.base.t K.base.p :=
  Network.PriceBoundedBy.of_dc_le rfl rfl (K.table_le_of_agrees hag hT)

/-! ### The bounds -/

/-- The `price-central` bound below a point of makespan `M`: if the certificate lists `T` or
`T+AL` and the level is `M − 1`, the cost bound of Proposition 3.8 computed and checked on
`priceNet` (`priceCostBound`); `0` (no bound) otherwise. -/
def priceCentralWith (level q : ℕ) (prices : List (ℕ × ℕ × ℕ)) (M : ℕ) : WithTop ℕ :=
  if K.base.triAssumed && level + 1 == M then
    priceCostBound K.priceNet K.base.c K.base.t K.base.p q level (K.base.priceMu prices)
  else 0

/-- Whether the certificate uses the kind `price-central`, for its fastest point or for a gap. -/
def usesPriceCentral : Bool :=
  K.base.fastest.isPriceCentral || K.base.gaps.any Kind2.isPriceCentral

/-- The bound named by a kind: the `price-central` bound, and `base` (the bounds of
`Cert2.check`) for the other kinds. -/
def boundWithP (base : Kind2 → ℕ → WithTop ℕ) : Kind2 → ℕ → WithTop ℕ
  | .priceCentral level q prices => K.priceCentralWith level q prices
  | g => base g

/-- Obligation 2 for `fastest price-central`: the first makespan is `0`, or `T` or `T+AL` is
listed, the level is the first makespan minus one, and the infeasibility check of Proposition
3.8 passes on `priceNet` (`priceFastOK`). -/
def fastCentralOK (level q : ℕ) (prices : List (ℕ × ℕ × ℕ)) : Bool :=
  match K.base.front.head? with
  | none => false
  | some x => decide (x.2 = 0) || (K.base.triAssumed && decide (level + 1 = x.2) &&
      priceFastOK K.priceNet K.base.t K.base.p q level (K.base.priceMu prices))

/-- Obligation 2: `fastCentralOK` for the kind `price-central`, `Cert2.fastestOK` with the bounds
`base` for the others. -/
def fastestOKP (base : Kind2 → ℕ → WithTop ℕ) : Bool :=
  match K.base.fastest with
  | .priceCentral level q prices => K.fastCentralOK level q prices
  | _ => K.base.fastestOK base

/-- Obligations 2 and 3, with the tables of `Cert2.boundsCheck` computed once. -/
def boundsCheckP : Bool :=
  let C := K.base
  let scale := durationScale C.weight
  let Tmax := C.maxLevel scale
  let wArr := Array.ofFn (n := C.n) fun i => C.weight i / scale
  let wS : Fin C.n → ℕ := fun i => wArr.getD i 0
  let dArr := Array.ofFn (n := C.n) C.dR
  let dbArr := Array.ofFn (n := C.n) C.dbR
  let base := C.boundWith scale Tmax (oneplaneTable wS C.c Tmax C.s)
    (C.rolesWith (fun i => dArr.getD i 0) (fun i => dbArr.getD i 0))
    (C.lagWith (fun i => dArr.getD i 0) (fun i => dbArr.getD i 0))
    (C.balWith (fun i => dArr.getD i 0) (fun i => dbArr.getD i 0))
    (C.searchWith (fun i => dArr.getD i 0) (fun i => dbArr.getD i 0))
  K.fastestOKP base && gapsOK (K.boundWithP base) C.front C.gaps

/-- The bounds of the checker, as specified: those of `Cert2.check`, and `price-central`. -/
def boundP : Kind2 → ℕ → WithTop ℕ := K.boundWithP K.base.bound

theorem boundsCheckP_eq :
    K.boundsCheckP = (K.fastestOKP K.base.bound && gapsOK K.boundP K.base.front K.base.gaps) := by
  have hwS : (fun i : Fin K.base.n => (Array.ofFn (n := K.base.n) fun i =>
      K.base.weight i / durationScale K.base.weight).getD i 0) =
      scaledDurations K.base.weight := by
    funext i
    simp [Array.getD_eq_getD_getElem?, scaledDurations]
  have hd : (fun i : Fin K.base.n => (Array.ofFn (n := K.base.n) K.base.dR).getD i 0) =
      K.base.dR := by
    funext i
    simp [Array.getD_eq_getD_getElem?]
  have hdb : (fun i : Fin K.base.n => (Array.ofFn (n := K.base.n) K.base.dbR).getD i 0) =
      K.base.dbR := by
    funext i
    simp [Array.getD_eq_getD_getElem?]
  simp only [boundsCheckP]
  rw [hwS, hd, hdb]
  rfl

/-- **The checker of a certificate that lists central flights and uses `price-central`**: the
obligations of `CentralCert.check`, with the kind `price-central` verified on the table of the
certificate. -/
def checkPrice : Bool :=
  K.base.headerOK && strictlyMonotone K.base.front && K.plansOK && K.base.lastOK &&
    K.boundsCheckP && K.entriesOK

/-! ### Without the kind, the checker is `CentralCert.check` -/

theorem fastestOKP_eq (base : Kind2 → ℕ → WithTop ℕ)
    (h : K.base.fastest.isPriceCentral = false) : K.fastestOKP base = K.base.fastestOK base := by
  unfold fastestOKP
  split
  · rename_i hk
    rw [hk] at h
    exact absurd h (by simp [Kind2.isPriceCentral])
  · rfl

theorem boundWithP_eq (base : Kind2 → ℕ → WithTop ℕ) {g : Kind2}
    (h : g.isPriceCentral = false) : K.boundWithP base g = base g := by
  cases g <;> first | rfl | exact absurd h (by simp [Kind2.isPriceCentral])

/-- **On a certificate that does not use `price-central`, `checkPrice` is `check`.** -/
theorem checkPrice_eq_check (h : K.usesPriceCentral = false) : K.checkPrice = K.check := by
  simp only [usesPriceCentral, Bool.or_eq_false_iff, List.any_eq_false] at h
  have hb : K.boundsCheckP = K.base.boundsCheck := by
    rw [boundsCheckP_eq, Cert2.boundsCheck_eq, K.fastestOKP_eq _ h.1]
    congr 1
    exact gapsOK_congr _ _ fun g hg => K.boundWithP_eq _ (by simpa using h.2 g hg)
  simp only [checkPrice, check, hb]

/-! ### Soundness -/

/-- **The `price-central` bound is a lower bound** on every network where the price bound of the
certificate's table holds: a feasible plan with makespan below `M` costs at least the bound below
`M`. -/
theorem priceCentralWith_le {dc : Fin K.base.n → Fin K.base.n → ℕ}
    (hPc : K.base.triAssumed = true →
      K.priceNet.PriceBoundedBy (K.base.network dc) K.base.t K.base.p)
    (hp : 0 < K.base.p) (level q : ℕ) (prices : List (ℕ × ℕ × ℕ))
    {P : Plan K.base.n K.base.t K.base.p} (hP : Feasible (K.base.network dc) P) {M : ℕ}
    (hM : planMakespan P < M) :
    K.priceCentralWith level q prices M ≤ (planCost K.base.c P : WithTop ℕ) := by
  unfold priceCentralWith
  split_ifs with hif
  · simp only [Bool.and_eq_true, beq_iff_eq] at hif
    exact priceCostBound_le_of_boundedBy (hPc hif.1) hp hP (by omega)
  · exact zero_le

/-- **Theorem 8.13, in terms of what the bounds use of the central table.** If `checkPrice`
accepts a certificate, its points are exactly the Pareto front of every feasible plan, for every
table `dc` of central flight durations that agrees with the listed entries and under which the
bounds of the certificate hold: those of `Cert2.check_sound_of_workBounded`, and, if the
certificate uses `price-central` and lists `T` or `T+AL`, the price bound of the certificate's
table (`Network.PriceBoundedBy`). -/
theorem checkPrice_sound_of_workBounded (h : K.checkPrice = true)
    (dc : Fin K.base.n → Fin K.base.n → ℕ) (hag : CentralAgrees dc K.central)
    (hD : K.base.schedAssumed = true → SchedDominated (K.base.network dc) K.base.t K.base.p)
    (hW : K.base.fastest = .work → K.base.triAssumed = true →
      WorkBounded (K.base.network dc) K.base.t K.base.p)
    (hPr : K.base.usesPrice = true → K.base.triAssumed = true →
      (K.base.network dc).PriceBounded K.base.t K.base.p)
    (hPc : K.usesPriceCentral = true → K.base.triAssumed = true →
      K.priceNet.PriceBoundedBy (K.base.network dc) K.base.t K.base.p) :
    IsParetoFront (achievable (K.base.network dc) K.base.c K.base.t K.base.p) K.base.front := by
  simp only [checkPrice, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hhead, hmono⟩, hplans⟩, hlast⟩, hbounds⟩, -⟩ := h
  simp only [plansOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hplans
  rw [boundsCheckP_eq, Bool.and_eq_true] at hbounds
  obtain ⟨hfast, hgaps⟩ := hbounds
  have hhead' := hhead
  simp only [Cert2.headerOK, Bool.and_eq_true, decide_eq_true_eq] at hhead'
  obtain ⟨⟨⟨⟨-, hp⟩, hpt⟩, -⟩, -⟩ := hhead'
  refine K.base.front_of_bounds hhead hmono hlast dc
    ⟨hplans.1, fun x hx => ⟨planOKC_feasible hag (hplans.2 x hx).1.1, (hplans.2 x hx).1.2,
      (hplans.2 x hx).2⟩⟩ K.boundP hgaps (fun g hg P hP M hM => ?_) fun {P} hP => ?_
  · -- Every bound named for a gap is a lower bound.
    by_cases hc : g.isPriceCentral = true
    · cases g with
      | priceCentral level q prices =>
        refine K.priceCentralWith_le (hPc ?_) hp level q prices hP hM
        simp only [usesPriceCentral, Bool.or_eq_true, List.any_eq_true]
        exact .inr ⟨_, hg, rfl⟩
      | _ => exact absurd hc (by simp [Kind2.isPriceCentral])
    · rw [boundP, K.boundWithP_eq _ (Bool.eq_false_iff.mpr hc)]
      refine K.base.bound_le hp hpt hD g (fun hpr => hPr ?_) hP hM
      simp only [Cert2.usesPrice, Bool.or_eq_true, List.any_eq_true]
      exact .inr ⟨g, hg, hpr⟩
  · -- No feasible plan is faster than the first point.
    by_cases hc : K.base.fastest.isPriceCentral = true
    · intro x hx
      cases hk : K.base.fastest with
      | priceCentral level q prices =>
        rw [Option.mem_def] at hx
        simp only [fastestOKP, hk, fastCentralOK, hx, Bool.or_eq_true, Bool.and_eq_true,
          decide_eq_true_eq] at hfast
        rcases hfast with h0 | ⟨⟨htri, hlev⟩, hok⟩
        · rw [h0]
          exact Nat.zero_le _
        · have hu : K.usesPriceCentral = true := by
            simp [usesPriceCentral, hk, Kind2.isPriceCentral]
          have := lt_makespan_of_priceFastOK_of_boundedBy (hPc hu htri) hp hok hP
          omega
      | _ => rw [hk] at hc; exact absurd hc (by simp [Kind2.isPriceCentral])
    · rw [K.fastestOKP_eq _ (Bool.eq_false_iff.mpr hc)] at hfast
      exact K.base.le_makespan_of_fastestOK hp hpt hD hW
        (fun hf => hPr (by simp [Cert2.usesPrice, hf])) hfast hP

/-- **Theorem 8.13 (the price bound on the listed central flights).** If `checkPrice` accepts a
certificate that lists central flights, its points are exactly the Pareto front of every feasible
plan, for every table `dc` of central flight durations that agrees with the listed entries
(`CentralAgrees`) and satisfies the assumptions the certificate lists: (A1-NS) for `A1-NS`, the
hub triangles (T) for `T+AL` and for `T`. This is the statement of Theorem 8.12
(`check_sound_listed`); the kind `price-central` reads the entries, as the plans do. -/
theorem checkPrice_sound_listed (h : K.checkPrice = true)
    (dc : Fin K.base.n → Fin K.base.n → ℕ) (hag : CentralAgrees dc K.central)
    (hA : K.base.assumptions.contains "A1-NS" = true → (K.base.network dc).A1NS)
    (hT : K.base.assumptions.contains "T+AL" = true → (K.base.network dc).ATriHub2)
    (hW : K.base.assumptions.contains "T" = true → (K.base.network dc).ATriHub2) :
    IsParetoFront (achievable (K.base.network dc) K.base.c K.base.t K.base.p) K.base.front := by
  have hhead : K.base.headerOK = true := by
    simp only [checkPrice, Bool.and_eq_true] at h
    exact h.1.1.1.1.1
  simp only [Cert2.headerOK, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true,
    Bool.not_eq_true'] at hhead
  obtain ⟨⟨⟨⟨-, -⟩, hpt⟩, -⟩, hal⟩ := hhead
  -- `T` or `T+AL` is listed: (T) holds.
  have htri : K.base.triAssumed = true → (K.base.network dc).ATriHub2 := fun ht => by
    rw [Cert2.triAssumed, Bool.or_eq_true] at ht
    exact ht.elim hW hT
  refine K.checkPrice_sound_of_workBounded h dc hag (fun hs => ?_)
    (fun _ ht => (htri ht).workBounded) (fun _ ht => (htri ht).priceBounded)
    fun _ ht => K.priceBoundedBy_of_agrees hag (htri ht)
  by_cases hAL : K.base.assumptions.contains "T+AL" = true
  · have haligned : K.base.aligned = true := hal.resolve_left fun hf => by
      rw [hAL] at hf
      exact Bool.noConfusion hf
    exact schedDominated_of_aligned (hT hAL) ((K.base.aligned_iff dc).mp haligned) hpt
  · exact schedDominated_of_A1NS
      (hA (K.base.contains_of_schedAssumed (Bool.eq_false_iff.mpr hAL) hs)) hpt

/-- **Theorem 8.13, minimal-elements form.** -/
theorem checkPrice_sound_listed_minimal (h : K.checkPrice = true)
    (dc : Fin K.base.n → Fin K.base.n → ℕ) (hag : CentralAgrees dc K.central)
    (hA : K.base.assumptions.contains "A1-NS" = true → (K.base.network dc).A1NS)
    (hT : K.base.assumptions.contains "T+AL" = true → (K.base.network dc).ATriHub2)
    (hW : K.base.assumptions.contains "T" = true → (K.base.network dc).ATriHub2) (x : ℕ × ℕ) :
    x ∈ K.base.front ↔
      Minimal (· ∈ achievable (K.base.network dc) K.base.c K.base.t K.base.p) x :=
  (K.checkPrice_sound_listed h dc hag hA hT hW).mem_iff_minimal x

/-- **Theorem 8.13 under (T)**: for every table that satisfies the hub triangles (T), and (A1-NS)
if the certificate lists `A1-NS`, and agrees with the listed entries. This is the statement for
the certificates `zeno` writes with the kind `price-central`, which list `T`. -/
theorem checkPrice_sound_tri (h : K.checkPrice = true) (dc : Fin K.base.n → Fin K.base.n → ℕ)
    (hag : CentralAgrees dc K.central) (hT : (K.base.network dc).ATriHub2)
    (hA : K.base.assumptions.contains "A1-NS" = true → (K.base.network dc).A1NS) :
    IsParetoFront (achievable (K.base.network dc) K.base.c K.base.t K.base.p) K.base.front :=
  K.checkPrice_sound_listed h dc hag hA (fun _ => hT) fun _ => hT

/-! ### What an accepted certificate lists -/

theorem entriesOK_of_checkPrice (h : K.checkPrice = true) : K.entriesOK = true := by
  simp only [checkPrice, Bool.and_eq_true] at h
  exact h.2

/-- **The `price-central` kind needs (T), gaps.** An accepted certificate with a `price-central`
gap lists `T` or `T+AL`: otherwise the gap's bound is `0`, below the cost of the point before the
gap. -/
theorem priceCentral_of_checkPrice (h : K.checkPrice = true) {level q : ℕ}
    {prices : List (ℕ × ℕ × ℕ)} (hg : Kind2.priceCentral level q prices ∈ K.base.gaps) :
    K.base.triAssumed = true := by
  simp only [checkPrice, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨-, hmono⟩, -⟩, -⟩, hbounds⟩, -⟩ := h
  rw [boundsCheckP_eq, Bool.and_eq_true] at hbounds
  obtain ⟨M, hM⟩ := Cert2.pos_of_gapsOK K.boundP K.base.front K.base.gaps hbounds.2 hmono _ hg
  by_contra hno
  rw [Bool.not_eq_true] at hno
  simp [boundP, boundWithP, priceCentralWith, hno] at hM

/-- **The `price-central` kind needs (T), fastest point.** An accepted certificate whose `fastest`
kind is `price-central` and whose first makespan `M_1` is not `0` lists `T` or `T+AL`, and its
level is `M_1 − 1`. -/
theorem fastest_priceCentral_of_checkPrice (h : K.checkPrice = true) {level q : ℕ}
    {prices : List (ℕ × ℕ × ℕ)} (hk : K.base.fastest = .priceCentral level q prices) :
    ∀ x ∈ K.base.front.head?, x.2 = 0 ∨ (K.base.triAssumed = true ∧ level + 1 = x.2) := by
  intro x hx
  simp only [checkPrice, Bool.and_eq_true] at h
  obtain ⟨⟨-, hbounds⟩, -⟩ := h
  rw [boundsCheckP_eq, Bool.and_eq_true] at hbounds
  obtain ⟨hfast, -⟩ := hbounds
  rw [Option.mem_def] at hx
  simp only [fastestOKP, hk, fastCentralOK, hx, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq] at hfast
  rcases hfast with h0 | ⟨⟨ht, hl⟩, -⟩
  · exact .inl h0
  · exact .inr ⟨ht, hl⟩

/-- **The statement of Theorem 8.13 is not empty.** An accepted certificate that lists `T` or
`T+AL` has a table of central flights that agrees with its entries and satisfies the hub
triangles (T): the table on which its `price-central` bounds were verified. -/
theorem exists_table_of_checkPrice (h : K.checkPrice = true) (ht : K.base.triAssumed = true) :
    ∃ dc : Fin K.base.n → Fin K.base.n → ℕ,
      CentralAgrees dc K.central ∧ (K.base.network dc).ATriHub2 :=
  ⟨K.table, K.table_agrees_of_entriesOK (K.entriesOK_of_checkPrice h),
    K.table_aTriHub2 (K.entriesOK_of_checkPrice h) ht⟩

end CentralCert

end ZenoFront
