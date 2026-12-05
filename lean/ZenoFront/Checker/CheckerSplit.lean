/-
Copyright (c) 2026 Hother. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ZenoFront.Checker.CheckerCentralPrice
public import ZenoFront.Bounds.LandingBound

/-!
# Case splits on the landings of the cities (Theorem 8.15)

The price bound of Proposition 3.8 holds for fractional plans, so it can stay below the cost of
every plan. The kind `split` of a certificate (`Kind2.split`) closes a gap by a **tree of case
splits** (`SplitTree`): a branch names a city `x` and a number `k`, and splits the plans by
their number of landings in `x`, at most `k` or at least `k + 1`; a leaf closes its case, the
plans whose landings are in a box (`LandBox`), by a price bound with charges on the landings
(Proposition 8.14, `Feasible.price_bound_landings_tri`). The two cases of a branch cover every
plan, because the number of landings of a plan in a city is a natural number: the cover is a
property of the shape of the tree, and the checker has nothing to test for it.

* `ZenoFront.leafBound`: the bound of a leaf in a box, computed by the dynamic programs of
  `PriceCheck.lean` on the charged weights and checked by `walkBoundOK` and `routeBoundOK`.
* `ZenoFront.treeBound`: the bound of a tree in a box, the least bound of its leaves.
* `ZenoFront.treeBound_le`: on a network whose central table is nowhere below that of the
  network of the checks, the bound of a tree in a box is at most the cost of every feasible plan
  of makespan at most the level whose landings are in the box.
* `ZenoFront.CentralCert.checkSplit`: the obligations of `CentralCert.checkPrice`, with one more
  kind of bound for the gaps, `split`, computed and checked on `CentralCert.priceNet`.
* `ZenoFront.CentralCert.checkSplit_sound_listed` (**Theorem 8.15**): if `checkSplit` accepts,
  the points are the Pareto front of the feasible plans for every table that agrees with the
  listed entries and satisfies the listed assumptions.
* `ZenoFront.CentralCert.checkSplit_sound_noEntries`: without listed central flights, for every
  table under (T).
* `ZenoFront.CentralCert.split_of_checkSplit`: a certificate that uses the kind lists `T` or
  `T+AL`.
* `ZenoFront.CentralCert.checkSplit_eq_checkPrice`: on a certificate without the kind,
  `checkSplit` is `checkPrice`.

`Cert2.check`, `CentralCert.check` and `CentralCert.checkPrice` are unchanged, and give the kind
no bound. A certificate without a `central` block is read with an empty list of entries: its
table is then the least table that (T) allows, and the statement is for every table under (T)
(`CentralCert.checkSplit_sound_tri`).
-/

@[expose] public section

namespace ZenoFront

variable {n t p : ℕ}

/-! ### Boxes of a branch -/

/-- The box of the plans with at most `k` landings in `x`. -/
def LandBox.atMost (B : LandBox n) (x : Fin n) (k : ℕ) : LandBox n :=
  Function.update B x ((B x).1, some (match (B x).2 with
    | some h => min h k
    | none => k))

/-- The box of the plans with at least `k` landings in `x`. -/
def LandBox.atLeast (B : LandBox n) (x : Fin n) (k : ℕ) : LandBox n :=
  Function.update B x (max (B x).1 k, (B x).2)

theorem InBox.atMost {B : LandBox n} {P : Plan n t p} (h : InBox B P) {x : Fin n} {k : ℕ}
    (hk : landCount x P ≤ k) : InBox (B.atMost x k) P := by
  intro y
  by_cases hy : y = x
  · subst hy
    simp only [LandBox.atMost, Function.update_self]
    refine ⟨(h y).1, fun m hm => ?_⟩
    have h2 := (h y).2
    cases hB : (B y).2 with
    | none =>
      simp only [hB, Option.mem_def, Option.some.injEq] at hm
      omega
    | some b =>
      simp only [hB, Option.mem_def, Option.some.injEq] at hm
      have := h2 b (by simp [hB])
      omega
  · simpa [LandBox.atMost, Function.update_of_ne hy] using h y

theorem InBox.atLeast {B : LandBox n} {P : Plan n t p} (h : InBox B P) {x : Fin n} {k : ℕ}
    (hk : k ≤ landCount x P) : InBox (B.atLeast x k) P := by
  intro y
  by_cases hy : y = x
  · subst hy
    simp only [LandBox.atLeast, Function.update_self]
    exact ⟨max_le (h y).1 hk, (h y).2⟩
  · simpa [LandBox.atLeast, Function.update_of_ne hy] using h y

/-! ### The bound of a leaf -/

/-- The charges of a leaf, as a function of the cities: a city not listed has charge `0`. -/
def chargeFn (n : ℕ) (charges : List (ℕ × ℤ)) (x : Fin n) : ℤ :=
  ((charges.find? fun e => e.1 == x.val).map fun e => e.2).getD 0

/-- **The bound of a leaf** in the box `B`, on the network `N` at the level `M`: with the walk
and route bounds of the dynamic programs for the charged weights (`landWeight`),
`⌈(p · V(M, C_G) + t · ρ(C_G) − ∑ x, ch x · k x) / q⌉` (as a natural number, `0` if negative),
where `k x` is the end of the range of `x` that the charge reads (`boxEnd`), or `⊤` when
`V(M, C_G) = ⊤`; `0` (no bound) if `q = 0`, if a check fails, or if a city with a charge `> 0`
has no upper end in the box. -/
def leafBound (N : Network n) (c : Fin n → ℕ) (t p M : ℕ) (B : LandBox n) (q : ℕ)
    (ch : Fin n → ℤ) (μ : Loc n → Loc n → ℕ) : WithTop ℕ :=
  let w := landWeight c q μ ch
  let tbl := walkTable N M w
  let arr := routeTable N μ
  let V : ℕ → Loc n → Option ℤ := fun τ x => (tbl.getD τ #[]).getD x.code none
  let ρ : Loc n → ℤ := fun x => (arr.getD x.code none).getD 0
  if decide (0 < q) && walkBoundOK N M w V && routeBoundOK N μ ρ && chargeSideOK B ch then
    match V M .cg with
    | none => ⊤
    | some v =>
      (((p * v + t * ρ .cg - ∑ x, ch x * (boxEnd B ch x : ℤ) + q - 1) / q).toNat : WithTop ℕ)
  else 0

/-- **The bound of a leaf is a lower bound** for the plans of its box: let `N'` have the hub
durations of `N` and a central table that is nowhere longer. Every feasible plan of `N` of
makespan at most `M` whose landings are in the box costs at least the bound computed on `N'`
(Proposition 8.14). -/
theorem leafBound_le {N N' : Network n} (hd : N'.d = N.d) (hdb : N'.dbar = N.dbar)
    (hdc : ∀ i j, N'.dc i j ≤ N.dc i j) (hp : 0 < p) {c : Fin n → ℕ} {M : ℕ} {B : LandBox n}
    {q : ℕ} {ch : Fin n → ℤ} {μ : Loc n → Loc n → ℕ} {P : Plan n t p} (hP : Feasible N P)
    (hM : planMakespan P ≤ M) (hB : InBox B P) :
    leafBound N' c t p M B q ch μ ≤ (planCost c P : WithTop ℕ) := by
  unfold leafBound
  dsimp only
  split_ifs with hok
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨hq, hwalk⟩, hroute⟩, hside⟩ := hok
    have hV := walkBoundOK_spec hwalk
    have hρ := routeBoundOK_spec hroute
    have key : ∀ v : ℤ, ((v : WithTop ℤ) ≤ optTop
        (((walkTable N' M (landWeight c q μ ch)).getD M #[]).getD (Loc.cg : Loc n).code none)) →
        (p : ℤ) * v + t * ((routeTable N' μ).getD (Loc.cg : Loc n).code none).getD 0 -
          ∑ x, ch x * (boxEnd B ch x : ℤ) ≤ q * planCost c P :=
      fun v hv => hP.price_bound_landings_tri hd hdb hdc hV hρ hv hM hB hside
    split
    · rename_i hnone
      exfalso
      refine not_forall_le_of_top (t := t) (q := 1)
        (r := ((routeTable N' μ).getD (Loc.cg : Loc n).code none).getD 0)
        (C := q * planCost c P + ∑ x, ch x * (boxEnd B ch x : ℤ)) hp fun v => ?_
      have := key v (by rw [hnone]; exact le_top)
      push_cast
      linarith
    · rename_i v hv
      have hb := key v (by rw [hv]; exact le_rfl)
      have hc := int_ceil_div_le_of_le_mul hq hb
      exact WithTop.coe_le_coe.mpr (Int.toNat_le.mpr hc)
  · exact zero_le

/-! ### The bound of a tree -/

/-- **The bound of a tree** in the box `B`: the bound of a leaf, and for a branch on the city
`x` at `k` the smaller of the bounds of its two subtrees, the first in the box of the plans with
at most `k` landings in `x` and the second in that of the plans with at least `k + 1`. A branch
that names no city of the instance gives `0` (no bound). -/
def treeBound (N : Network n) (c : Fin n → ℕ) (t p M : ℕ) (priceMu : List (ℕ × ℕ × ℕ) →
    Loc n → Loc n → ℕ) : LandBox n → SplitTree → WithTop ℕ
  | B, .leaf q charges prices => leafBound N c t p M B q (chargeFn n charges) (priceMu prices)
  | B, .branch city k low high =>
    if h : city < n then
      min (treeBound N c t p M priceMu (B.atMost ⟨city, h⟩ k) low)
        (treeBound N c t p M priceMu (B.atLeast ⟨city, h⟩ (k + 1)) high)
    else 0

/-- **The bound of a tree is a lower bound** for the plans of its box. The two cases of a branch
cover them: a plan has at most `k` landings in the city, or at least `k + 1`. -/
theorem treeBound_le {N N' : Network n} (hd : N'.d = N.d) (hdb : N'.dbar = N.dbar)
    (hdc : ∀ i j, N'.dc i j ≤ N.dc i j) (hp : 0 < p) {c : Fin n → ℕ} {M : ℕ}
    (priceMu : List (ℕ × ℕ × ℕ) → Loc n → Loc n → ℕ) {P : Plan n t p} (hP : Feasible N P)
    (hM : planMakespan P ≤ M) :
    ∀ (T : SplitTree) (B : LandBox n), InBox B P →
      treeBound N' c t p M priceMu B T ≤ (planCost c P : WithTop ℕ)
  | .leaf q charges prices, B, hB => by
    simp only [treeBound]
    exact leafBound_le hd hdb hdc hp hP hM hB
  | .branch city k low high, B, hB => by
    simp only [treeBound]
    split_ifs with h
    · rcases Nat.lt_or_ge k (landCount ⟨city, h⟩ P) with hgt | hle
      · exact (min_le_right _ _).trans
          (treeBound_le hd hdb hdc hp priceMu hP hM high _ (hB.atLeast hgt))
      · exact (min_le_left _ _).trans
          (treeBound_le hd hdb hdc hp priceMu hP hM low _ (hB.atMost hle))
    · exact zero_le

/-- Whether a kind is `split`. -/
def Kind2.isSplit : Kind2 → Bool
  | .split .. => true
  | _ => false

namespace CentralCert

variable (K : CentralCert)

/-! ### The bounds -/

/-- The `split` bound below a point of makespan `M`: if the certificate lists `T` or `T+AL` and
the level is `M − 1`, the bound of the tree in the box of all plans, computed and checked on
`priceNet` (`treeBound`); `0` (no bound) otherwise. -/
def splitWith (level : ℕ) (tree : SplitTree) (M : ℕ) : WithTop ℕ :=
  if K.base.triAssumed && level + 1 == M then
    treeBound K.priceNet K.base.c K.base.t K.base.p level K.base.priceMu
      (LandBox.all K.base.n) tree
  else 0

/-- Whether the certificate uses the kind `split`, for a gap. -/
def usesSplit : Bool := K.base.gaps.any Kind2.isSplit

/-- The bound named by a kind: the `split` bound, and those of `checkPrice` (`boundWithP`) for
the other kinds. -/
def boundWithS (base : Kind2 → ℕ → WithTop ℕ) : Kind2 → ℕ → WithTop ℕ
  | .split level tree => K.splitWith level tree
  | g => K.boundWithP base g

/-- Obligations 2 and 3, with the tables of `Cert2.boundsCheck` computed once. -/
def boundsCheckS : Bool :=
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
  K.fastestOKP base && gapsOK (K.boundWithS base) C.front C.gaps

/-- The bounds of the checker, as specified: those of `checkPrice`, and `split`. -/
def boundS : Kind2 → ℕ → WithTop ℕ := K.boundWithS K.base.bound

theorem boundsCheckS_eq :
    K.boundsCheckS = (K.fastestOKP K.base.bound && gapsOK K.boundS K.base.front K.base.gaps) := by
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
  simp only [boundsCheckS]
  rw [hwS, hd, hdb]
  rfl

/-- **The checker of a certificate that uses `split`**: the obligations of
`CentralCert.checkPrice`, with the kind `split` verified on the table of the certificate. -/
def checkSplit : Bool :=
  K.base.headerOK && strictlyMonotone K.base.front && K.plansOK && K.base.lastOK &&
    K.boundsCheckS && K.entriesOK

/-! ### Without the kind, the checker is `CentralCert.checkPrice` -/

theorem boundWithS_eq (base : Kind2 → ℕ → WithTop ℕ) {g : Kind2} (h : g.isSplit = false) :
    K.boundWithS base g = K.boundWithP base g := by
  cases g <;> first | rfl | exact absurd h (by simp [Kind2.isSplit])

/-- **On a certificate that does not use `split`, `checkSplit` is `checkPrice`.** -/
theorem checkSplit_eq_checkPrice (h : K.usesSplit = false) : K.checkSplit = K.checkPrice := by
  simp only [usesSplit, List.any_eq_false] at h
  have hb : K.boundsCheckS = K.boundsCheckP := by
    rw [boundsCheckS_eq, boundsCheckP_eq]
    congr 1
    exact gapsOK_congr _ _ fun g hg => K.boundWithS_eq _ (by simpa using h g hg)
  simp only [checkSplit, checkPrice, hb]

/-! ### Soundness -/

/-- **The `split` bound is a lower bound** on every network with the hub durations of the
certificate whose central table is nowhere below the table of the certificate: a feasible plan
with makespan below `M` costs at least the bound below `M`. -/
theorem splitWith_le {dc : Fin K.base.n → Fin K.base.n → ℕ}
    (hle : K.base.triAssumed = true → ∀ i j, K.table i j ≤ dc i j) (hp : 0 < K.base.p)
    (level : ℕ) (tree : SplitTree) {P : Plan K.base.n K.base.t K.base.p}
    (hP : Feasible (K.base.network dc) P) {M : ℕ} (hM : planMakespan P < M) :
    K.splitWith level tree M ≤ (planCost K.base.c P : WithTop ℕ) := by
  unfold splitWith
  split_ifs with hif
  · simp only [Bool.and_eq_true, beq_iff_eq] at hif
    exact treeBound_le (N := K.base.network dc) (N' := K.priceNet) rfl rfl (hle hif.1) hp _ hP
      (by omega) tree _ (inBox_all P)
  · exact zero_le

/-- **Theorem 8.15 (case splits on the landings).** If `checkSplit` accepts a certificate, its
points are exactly the Pareto front of every feasible plan, for every table `dc` of central
flight durations that agrees with the listed entries (`CentralAgrees`) and satisfies the
assumptions the certificate lists: (A1-NS) for `A1-NS`, the hub triangles (T) for `T+AL` and for
`T`. This is the statement of Theorems 8.12 and 8.13; the kind `split` reads the entries, as the
kind `price-central` does. -/
theorem checkSplit_sound_listed (h : K.checkSplit = true)
    (dc : Fin K.base.n → Fin K.base.n → ℕ) (hag : CentralAgrees dc K.central)
    (hA : K.base.assumptions.contains "A1-NS" = true → (K.base.network dc).A1NS)
    (hT : K.base.assumptions.contains "T+AL" = true → (K.base.network dc).ATriHub2)
    (hW : K.base.assumptions.contains "T" = true → (K.base.network dc).ATriHub2) :
    IsParetoFront (achievable (K.base.network dc) K.base.c K.base.t K.base.p) K.base.front := by
  simp only [checkSplit, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hhead, hmono⟩, hplans⟩, hlast⟩, hbounds⟩, -⟩ := h
  simp only [plansOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hplans
  rw [boundsCheckS_eq, Bool.and_eq_true] at hbounds
  obtain ⟨hfast, hgaps⟩ := hbounds
  have hhead' := hhead
  simp only [Cert2.headerOK, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true,
    Bool.not_eq_true'] at hhead'
  obtain ⟨⟨⟨⟨-, hp⟩, hpt⟩, -⟩, hal⟩ := hhead'
  -- `T` or `T+AL` is listed: (T) holds.
  have htri : K.base.triAssumed = true → (K.base.network dc).ATriHub2 := fun ht => by
    rw [Cert2.triAssumed, Bool.or_eq_true] at ht
    exact ht.elim hW hT
  have hD : K.base.schedAssumed = true → SchedDominated (K.base.network dc) K.base.t K.base.p := by
    intro hs
    by_cases hAL : K.base.assumptions.contains "T+AL" = true
    · have haligned : K.base.aligned = true := hal.resolve_left fun hf => by
        rw [hAL] at hf
        exact Bool.noConfusion hf
      exact schedDominated_of_aligned (hT hAL) ((K.base.aligned_iff dc).mp haligned) hpt
    · exact schedDominated_of_A1NS
        (hA (K.base.contains_of_schedAssumed (Bool.eq_false_iff.mpr hAL) hs)) hpt
  have hPr : K.base.triAssumed = true → (K.base.network dc).PriceBounded K.base.t K.base.p :=
    fun ht => (htri ht).priceBounded
  have hPc : K.base.triAssumed = true →
      K.priceNet.PriceBoundedBy (K.base.network dc) K.base.t K.base.p :=
    fun ht => K.priceBoundedBy_of_agrees hag (htri ht)
  refine K.base.front_of_bounds hhead hmono hlast dc
    ⟨hplans.1, fun x hx => ⟨planOKC_feasible hag (hplans.2 x hx).1.1, (hplans.2 x hx).1.2,
      (hplans.2 x hx).2⟩⟩ K.boundS hgaps (fun g hg P hP M hM => ?_) fun {P} hP => ?_
  · -- Every bound named for a gap is a lower bound.
    cases g with
    | split level tree =>
      exact K.splitWith_le (fun ht => K.table_le_of_agrees hag (htri ht)) hp level tree hP hM
    | priceCentral level q prices => exact K.priceCentralWith_le hPc hp level q prices hP hM
    | _ =>
      rw [boundS, K.boundWithS_eq _ rfl, K.boundWithP_eq _ rfl]
      exact K.base.bound_le hp hpt hD _ (fun _ => hPr) hP hM
  · -- No feasible plan is faster than the first point.
    by_cases hc : K.base.fastest.isPriceCentral = true
    · intro x hx
      cases hk : K.base.fastest with
      | priceCentral level q prices =>
        rw [Option.mem_def] at hx
        simp only [fastestOKP, hk, fastCentralOK, hx, Bool.or_eq_true, Bool.and_eq_true,
          decide_eq_true_eq] at hfast
        rcases hfast with h0 | ⟨⟨htri', hlev⟩, hok⟩
        · rw [h0]
          exact Nat.zero_le _
        · have := lt_makespan_of_priceFastOK_of_boundedBy (hPc htri') hp hok hP
          omega
      | _ => rw [hk] at hc; exact absurd hc (by simp [Kind2.isPriceCentral])
    · rw [K.fastestOKP_eq _ (Bool.eq_false_iff.mpr hc)] at hfast
      exact K.base.le_makespan_of_fastestOK hp hpt hD (fun _ ht => (htri ht).workBounded)
        (fun _ => hPr) hfast hP

/-- **Theorem 8.15, minimal-elements form.** -/
theorem checkSplit_sound_listed_minimal (h : K.checkSplit = true)
    (dc : Fin K.base.n → Fin K.base.n → ℕ) (hag : CentralAgrees dc K.central)
    (hA : K.base.assumptions.contains "A1-NS" = true → (K.base.network dc).A1NS)
    (hT : K.base.assumptions.contains "T+AL" = true → (K.base.network dc).ATriHub2)
    (hW : K.base.assumptions.contains "T" = true → (K.base.network dc).ATriHub2) (x : ℕ × ℕ) :
    x ∈ K.base.front ↔
      Minimal (· ∈ achievable (K.base.network dc) K.base.c K.base.t K.base.p) x :=
  (K.checkSplit_sound_listed h dc hag hA hT hW).mem_iff_minimal x

/-- **Theorem 8.15 under (T)**: for every table that satisfies the hub triangles (T), and (A1-NS)
if the certificate lists `A1-NS`, and agrees with the listed entries. With no entry (a
certificate without a `central` block), this is every table under (T). -/
theorem checkSplit_sound_tri (h : K.checkSplit = true) (dc : Fin K.base.n → Fin K.base.n → ℕ)
    (hag : CentralAgrees dc K.central) (hT : (K.base.network dc).ATriHub2)
    (hA : K.base.assumptions.contains "A1-NS" = true → (K.base.network dc).A1NS) :
    IsParetoFront (achievable (K.base.network dc) K.base.c K.base.t K.base.p) K.base.front :=
  K.checkSplit_sound_listed h dc hag hA (fun _ => hT) fun _ => hT

/-- Every table agrees with an empty list of entries. -/
theorem centralAgrees_nil {n : ℕ} (dc : Fin n → Fin n → ℕ) : CentralAgrees dc [] := by
  intro e he
  simp at he

/-- **Theorem 8.15 for a certificate without listed central flights**: if `checkSplit` accepts a
certificate with no entry, its points are the Pareto front of every feasible plan for every
central table that satisfies the hub triangles (T), and (A1-NS) if the certificate lists `A1-NS`.
This is the statement for the certificates that `zeno --splits` writes when no plan flies between
central cities and no bound is verified on listed flights. -/
theorem checkSplit_sound_noEntries (hK : K.central = []) (h : K.checkSplit = true)
    (dc : Fin K.base.n → Fin K.base.n → ℕ) (hT : (K.base.network dc).ATriHub2)
    (hA : K.base.assumptions.contains "A1-NS" = true → (K.base.network dc).A1NS) :
    IsParetoFront (achievable (K.base.network dc) K.base.c K.base.t K.base.p) K.base.front :=
  K.checkSplit_sound_tri h dc (hK ▸ centralAgrees_nil dc) hT hA

/-! ### What an accepted certificate lists -/

theorem entriesOK_of_checkSplit (h : K.checkSplit = true) : K.entriesOK = true := by
  simp only [checkSplit, Bool.and_eq_true] at h
  exact h.2

/-- **The `split` kind needs (T).** An accepted certificate with a `split` gap lists `T` or
`T+AL`: otherwise the gap's bound is `0`, below the cost of the point before the gap. -/
theorem split_of_checkSplit (h : K.checkSplit = true) {level : ℕ} {tree : SplitTree}
    (hg : Kind2.split level tree ∈ K.base.gaps) : K.base.triAssumed = true := by
  simp only [checkSplit, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨-, hmono⟩, -⟩, -⟩, hbounds⟩, -⟩ := h
  rw [boundsCheckS_eq, Bool.and_eq_true] at hbounds
  obtain ⟨M, hM⟩ := Cert2.pos_of_gapsOK K.boundS K.base.front K.base.gaps hbounds.2 hmono _ hg
  by_contra hno
  rw [Bool.not_eq_true] at hno
  simp [boundS, boundWithS, splitWith, hno] at hM

/-- **The statement of Theorem 8.15 is not empty.** An accepted certificate that lists `T` or
`T+AL` has a table of central flights that agrees with its entries and satisfies the hub
triangles (T): the table on which its `split` bounds were verified. -/
theorem exists_table_of_checkSplit (h : K.checkSplit = true) (ht : K.base.triAssumed = true) :
    ∃ dc : Fin K.base.n → Fin K.base.n → ℕ,
      CentralAgrees dc K.central ∧ (K.base.network dc).ATriHub2 :=
  ⟨K.table, K.table_agrees_of_entriesOK (K.entriesOK_of_checkSplit h),
    K.table_aTriHub2 (K.entriesOK_of_checkSplit h) ht⟩

end CentralCert

end ZenoFront
