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

* `ZenoFront.gLeafBound`, `ZenoFront.gTreeBound`, `ZenoFront.gTreeBound_le` (Theorem 8.17(a)):
  the bounds of a leaf and of a tree on a flight graph, at a level `some M` or without time
  (`none`, `ZenoFront.gWalkEnd`), and the proof that they are lower bounds for the plans of the
  box whose makespan fits the level. The bounds below are their values on `Network.toGraph`.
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

**Case splits on the flights (Theorem 8.20).** A tree may also branch on the number of flights
from one location to another (`SplitTree.fbranch`), and close a case by a leaf with charges on the
flights (`SplitTree.fleaf`, Proposition 8.19). The bound of a tree is taken in a box on the landings
and a box on the flights (`gTreeBoundF`); `gTreeBound` is its value in the box on the flights of all
plans, and satisfies on the leaves and the branches on the cities the equations that defined it
before (`gTreeBound_leaf`, `gTreeBound_branch`): old trees have the same bounds.

* `ZenoFront.gLeafBoundF`, `ZenoFront.gLeafBoundF_le`: the bound of a leaf with charged flights.
* `ZenoFront.gTreeBoundF`, `ZenoFront.gTreeBoundF_le` (**Theorem 8.20(a)**): the bound of a tree in
  two boxes is a lower bound for the plans of both.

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

/-! ### Boxes of a branch on a flight -/

/-- The box of the plans with at most `k` flights from `a` to `b`. -/
def FlightBox.atMost (F : FlightBox n) (a b : Loc n) (k : ℕ) : FlightBox n := fun x y =>
  if x = a ∧ y = b then ((F x y).1, some (match (F x y).2 with
    | some h => min h k
    | none => k))
  else F x y

/-- The box of the plans with at least `k` flights from `a` to `b`. -/
def FlightBox.atLeast (F : FlightBox n) (a b : Loc n) (k : ℕ) : FlightBox n := fun x y =>
  if x = a ∧ y = b then (max (F x y).1 k, (F x y).2) else F x y

theorem InFBox.atMost {F : FlightBox n} {P : Plan n t p} (h : InFBox F P) {a b : Loc n} {k : ℕ}
    (hk : flightCount a b P ≤ k) : InFBox (F.atMost a b k) P := by
  intro x y
  by_cases hxy : x = a ∧ y = b
  · obtain ⟨rfl, rfl⟩ := hxy
    simp only [FlightBox.atMost, and_self, ite_true]
    refine ⟨(h x y).1, fun m hm => ?_⟩
    have h2 := (h x y).2
    cases hB : (F x y).2 with
    | none =>
      simp only [hB, Option.mem_def, Option.some.injEq] at hm
      omega
    | some u =>
      simp only [hB, Option.mem_def, Option.some.injEq] at hm
      have := h2 u (by simp [hB])
      omega
  · simpa only [FlightBox.atMost, hxy, ite_false] using h x y

theorem InFBox.atLeast {F : FlightBox n} {P : Plan n t p} (h : InFBox F P) {a b : Loc n} {k : ℕ}
    (hk : k ≤ flightCount a b P) : InFBox (F.atLeast a b k) P := by
  intro x y
  by_cases hxy : x = a ∧ y = b
  · obtain ⟨rfl, rfl⟩ := hxy
    simp only [FlightBox.atLeast, and_self, ite_true]
    exact ⟨max_le (h x y).1 hk, (h x y).2⟩
  · simpa only [FlightBox.atLeast, hxy, ite_false] using h x y

/-- The location numbered `i` by `Loc.code`, if any. -/
def Loc.ofCode? (n i : ℕ) : Option (Loc n) :=
  if h0 : i = 0 then some .ci
  else if h : i ≤ n then some (.city ⟨i - 1, by omega⟩)
  else if i = n + 1 then some .cg
  else none

/-- The charged flights of a leaf, from their codes: `none` if a code names no location. -/
def fchargeLocs (n : ℕ) (fcharges : List (ℕ × ℕ × ℤ)) : Option (List (Loc n × Loc n × ℤ)) :=
  fcharges.mapM fun e => do
    let a ← Loc.ofCode? n e.1
    let b ← Loc.ofCode? n e.2.1
    pure (a, b, e.2.2)

/-! ### The bound of a leaf -/

/-- The charges of a leaf, as a function of the cities: a city not listed has charge `0`. -/
def chargeFn (n : ℕ) (charges : List (ℕ × ℤ)) (x : Fin n) : ℤ :=
  ((charges.find? fun e => e.1 == x.val).map fun e => e.2).getD 0

/-- A makespan **fits a level**: it is at most the level `some M`, and any makespan fits the
level `none` (no level: the bounds without time, for the cost floor). -/
def FitsLevel (lvl : Option ℕ) (m : ℕ) : Prop := ∀ M ∈ lvl, m ≤ M

theorem fitsLevel_none (m : ℕ) : FitsLevel none m := fun _ h => by simp at h

theorem fitsLevel_some {M m : ℕ} : FitsLevel (some M) m ↔ m ≤ M := by simp [FitsLevel]

/-- **The end of the walk bound of a flight graph at a level**, by the dynamic programs, checked:
at the level `some M`, the value at `(M, C_G)` of the table of `gWalkTable`, if it passes
`gWalkBoundOK`; at the level `none`, the value at `C_G` of the table without time (`gPotTable`),
if it passes `gFreeBoundOK`. The result is `none` if the check fails, `some none` if the value is
`⊤`. -/
def gWalkEnd (U : FlightGraph n) (lvl : Option ℕ) (w : Loc n → Loc n → ℤ) : Option (Option ℤ) :=
  match lvl with
  | some M =>
    let tbl := gWalkTable U M w
    let V : ℕ → Loc n → Option ℤ := fun τ x => (tbl.getD τ #[]).getD x.code none
    if gWalkBoundOK U M w V then some (V M .cg) else none
  | none =>
    let arr := gPotTable U w
    let V : Loc n → Option ℤ := fun x => arr.getD x.code none
    if gFreeBoundOK U w V then some (V .cg) else none

/-- An end returned by `gWalkEnd` is at most the value at `C_G` of a walk bound up to every
makespan that fits the level. -/
theorem gWalkEnd_spec {U : FlightGraph n} {lvl : Option ℕ} {w : Loc n → Loc n → ℤ}
    {e : Option ℤ} (h : gWalkEnd U lvl w = some e) {m : ℕ} (hm : FitsLevel lvl m) :
    ∃ V : ℕ → Loc n → WithTop ℤ, U.IsWalkBound m w V ∧ optTop e ≤ V m .cg := by
  cases lvl with
  | some M =>
    have hmM : m ≤ M := fitsLevel_some.mp hm
    simp only [gWalkEnd] at h
    split_ifs at h with hok
    have hV := gWalkBoundOK_spec hok
    refine ⟨_, hV.of_le hmM, ?_⟩
    rw [← Option.some.inj h]
    exact hV.wait_le hmM le_rfl
  | none =>
    simp only [gWalkEnd] at h
    split_ifs at h with hok
    refine ⟨_, (gFreeBoundOK_spec hok).isWalkBound m, ?_⟩
    rw [← Option.some.inj h]

/-- **The bound of a leaf on a flight graph**, in the box `B` at a level: with the route bound
of the dynamic program and the end `v` of the walk bound for the charged weights (`landWeight`,
`gWalkEnd`), `⌈(p · v + t · ρ(C_G) − ∑ x, ch x · k x) / q⌉` (as a natural number, `0` if
negative), where `k x` is the end of the range of `x` that the charge reads (`boxEnd`), or `⊤`
when `v = ⊤`; `0` (no bound) if `q = 0`, if a check fails, or if a city with a charge `> 0` has
no upper end in the box. At the level `none` the walk bound is without time, and the bound holds
for every makespan. A location that the route program does not reach from `C_I` gets the largest
value of its table (`potMax`): on a directed graph a flight may leave such a location, and the
inequality of that flight then holds. On a network every location is reached. -/
def gLeafBound (U : FlightGraph n) (c : Fin n → ℕ) (t p : ℕ) (lvl : Option ℕ) (B : LandBox n)
    (q : ℕ) (ch : Fin n → ℤ) (μ : Loc n → Loc n → ℕ) : WithTop ℕ :=
  let arr := gRouteTable U μ
  let far := potMax arr
  let ρ : Loc n → ℤ := fun x => (arr.getD x.code none).getD far
  if decide (0 < q) && gRouteBoundOK U μ ρ && chargeSideOK B ch then
    match gWalkEnd U lvl (landWeight c q μ ch) with
    | none => 0
    | some none => ⊤
    | some (some v) =>
      (((p * v + t * ρ .cg - ∑ x, ch x * (boxEnd B ch x : ℤ) + q - 1) / q).toNat : WithTop ℕ)
  else 0

/-- **The bound of a leaf is a lower bound, on a flight graph** (Proposition 8.14 for flight
graphs, Proposition 8.16(a) at the level `none`): let every flight of `U` be a flight of `U'`
that lasts at most as long (in particular `U' = U`), and `p ≥ 1`. Every feasible plan of `U`
whose makespan fits the level and whose landings are in the box costs at least the bound computed
on `U'`. -/
theorem gLeafBound_le {U U' : FlightGraph n}
    (hU : ∀ a b δ, U.dur a b = some δ → ∃ δ', δ' ≤ δ ∧ U'.dur a b = some δ') (hp : 0 < p)
    {c : Fin n → ℕ} {lvl : Option ℕ} {B : LandBox n} {q : ℕ} {ch : Fin n → ℤ}
    {μ : Loc n → Loc n → ℕ} {P : Plan n t p} (hP : GFeasible U P)
    (hM : FitsLevel lvl (planMakespan P)) (hB : InBox B P) :
    gLeafBound U' c t p lvl B q ch μ ≤ (planCost c P : WithTop ℕ) := by
  unfold gLeafBound
  dsimp only
  split_ifs with hok
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨hq, hroute⟩, hside⟩ := hok
    have hρ : U.IsRouteBound μ _ := (gRouteBoundOK_spec hroute).mono fun a b δ hd => by
      obtain ⟨δ', -, h⟩ := hU a b δ hd
      exact ⟨δ', h⟩
    split
    · exact zero_le
    · rename_i hend
      obtain ⟨V, hV, hle⟩ := gWalkEnd_spec hend hM
      exact absurd (top_le_iff.mp hle) (hP.walkBound_ne_top (hV.mono hU) hp le_rfl)
    · rename_i v hend
      obtain ⟨V, hV, hle⟩ := gWalkEnd_spec hend hM
      have hb := hP.price_bound_landings_of_mem (hV.mono hU) hρ hle le_rfl hB hside
      have hc := int_ceil_div_le_of_le_mul hq hb
      exact WithTop.coe_le_coe.mpr (Int.toNat_le.mpr hc)
  · exact zero_le

/-- **The bound of a leaf** in the box `B`, on the network `N` at the level `M`: with the walk
and route bounds of the dynamic programs for the charged weights (`landWeight`),
`⌈(p · V(M, C_G) + t · ρ(C_G) − ∑ x, ch x · k x) / q⌉` (as a natural number, `0` if negative),
where `k x` is the end of the range of `x` that the charge reads (`boxEnd`), or `⊤` when
`V(M, C_G) = ⊤`; `0` (no bound) if `q = 0`, if a check fails, or if a city with a charge `> 0`
has no upper end in the box. It is `gLeafBound` on the flight graph of `N`. -/
def leafBound (N : Network n) (c : Fin n → ℕ) (t p M : ℕ) (B : LandBox n) (q : ℕ)
    (ch : Fin n → ℤ) (μ : Loc n → Loc n → ℕ) : WithTop ℕ :=
  gLeafBound N.toGraph c t p (some M) B q ch μ

/-- **The bound of a leaf is a lower bound** for the plans of its box: let `N'` have the hub
durations of `N` and a central table that is nowhere longer. Every feasible plan of `N` of
makespan at most `M` whose landings are in the box costs at least the bound computed on `N'`
(Proposition 8.14). -/
theorem leafBound_le {N N' : Network n} (hd : N'.d = N.d) (hdb : N'.dbar = N.dbar)
    (hdc : ∀ i j, N'.dc i j ≤ N.dc i j) (hp : 0 < p) {c : Fin n → ℕ} {M : ℕ} {B : LandBox n}
    {q : ℕ} {ch : Fin n → ℤ} {μ : Loc n → Loc n → ℕ} {P : Plan n t p} (hP : Feasible N P)
    (hM : planMakespan P ≤ M) (hB : InBox B P) :
    leafBound N' c t p M B q ch μ ≤ (planCost c P : WithTop ℕ) :=
  gLeafBound_le (Network.toGraph_le_of_dc_le hd hdb hdc) hp ((feasible_iff_gFeasible N P).mp hP)
    (fitsLevel_some.mpr hM) hB

/-- **The bound of a leaf with charged flights on a flight graph**, in the boxes `B` (landings)
and `F` (flights) at a level: as `gLeafBound`, for the weights with charged flights
(`flightWeight`), with `∑ (a, b, κ), κ · k_{ab}` subtracted as well, where `k_{ab}` is the end of
the range of the flight in `F` that its charge reads (`fboxEnd`); `0` (no bound) if a charged
flight with a charge `> 0` has no upper end in `F`. -/
def gLeafBoundF (U : FlightGraph n) (c : Fin n → ℕ) (t p : ℕ) (lvl : Option ℕ) (B : LandBox n)
    (F : FlightBox n) (q : ℕ) (ch : Fin n → ℤ) (fch : List (Loc n × Loc n × ℤ))
    (μ : Loc n → Loc n → ℕ) : WithTop ℕ :=
  let arr := gRouteTable U μ
  let far := potMax arr
  let ρ : Loc n → ℤ := fun x => (arr.getD x.code none).getD far
  if decide (0 < q) && gRouteBoundOK U μ ρ && chargeSideOK B ch && fchargeSideOK F fch then
    match gWalkEnd U lvl (flightWeight c q μ ch fch) with
    | none => 0
    | some none => ⊤
    | some (some v) =>
      (((p * v + t * ρ .cg - ∑ x, ch x * (boxEnd B ch x : ℤ) -
        (fch.map fun e => e.2.2 * (fboxEnd F e : ℤ)).sum + q - 1) / q).toNat : WithTop ℕ)
  else 0

/-- **The bound of a leaf with charged flights is a lower bound, on a flight graph**: under the
hypotheses of `gLeafBound_le`, every feasible plan of `U` whose makespan fits the level, whose
landings are in `B` and whose numbers of flights are in `F` costs at least the bound computed on
`U'`. -/
theorem gLeafBoundF_le {U U' : FlightGraph n}
    (hU : ∀ a b δ, U.dur a b = some δ → ∃ δ', δ' ≤ δ ∧ U'.dur a b = some δ') (hp : 0 < p)
    {c : Fin n → ℕ} {lvl : Option ℕ} {B : LandBox n} {F : FlightBox n} {q : ℕ}
    {ch : Fin n → ℤ} {fch : List (Loc n × Loc n × ℤ)} {μ : Loc n → Loc n → ℕ}
    {P : Plan n t p} (hP : GFeasible U P) (hM : FitsLevel lvl (planMakespan P))
    (hB : InBox B P) (hF : InFBox F P) :
    gLeafBoundF U' c t p lvl B F q ch fch μ ≤ (planCost c P : WithTop ℕ) := by
  unfold gLeafBoundF
  dsimp only
  split_ifs with hok
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨hq, hroute⟩, hside⟩, hfside⟩ := hok
    have hρ : U.IsRouteBound μ _ := (gRouteBoundOK_spec hroute).mono fun a b δ hd => by
      obtain ⟨δ', -, h⟩ := hU a b δ hd
      exact ⟨δ', h⟩
    split
    · exact zero_le
    · rename_i hend
      obtain ⟨V, hV, hle⟩ := gWalkEnd_spec hend hM
      exact absurd (top_le_iff.mp hle) (hP.walkBound_ne_top (hV.mono hU) hp le_rfl)
    · rename_i v hend
      obtain ⟨V, hV, hle⟩ := gWalkEnd_spec hend hM
      have hb := hP.price_bound_flights_of_mem (hV.mono hU) hρ hle le_rfl hB hside hF hfside
      have hc := int_ceil_div_le_of_le_mul hq hb
      exact WithTop.coe_le_coe.mpr (Int.toNat_le.mpr hc)
  · exact zero_le

/-! ### The bound of a tree -/

/-- **The bound of a tree on a flight graph**, in the boxes `B` (landings) and `F` (flights) at
a level: the bound of a leaf (`gLeafBound`, or `gLeafBoundF` for a leaf with charged flights);
for a branch on the city `x` at `k` the smaller of the bounds of its two subtrees, the first in
the box of the plans with at most `k` landings in `x` and the second in that of the plans with at
least `k + 1`; for a branch on the flight `a → b` at `k` the same with the numbers of flights from
`a` to `b`. A branch that names no city of the instance, a branch or a leaf that names no
location, gives `0` (no bound). -/
def gTreeBoundF (U : FlightGraph n) (c : Fin n → ℕ) (t p : ℕ) (lvl : Option ℕ)
    (priceMu : List (ℕ × ℕ × ℕ) → Loc n → Loc n → ℕ) :
    LandBox n → FlightBox n → SplitTree → WithTop ℕ
  | B, _, .leaf q charges prices => gLeafBound U c t p lvl B q (chargeFn n charges) (priceMu prices)
  | B, F, .branch city k low high =>
    if h : city < n then
      min (gTreeBoundF U c t p lvl priceMu (B.atMost ⟨city, h⟩ k) F low)
        (gTreeBoundF U c t p lvl priceMu (B.atLeast ⟨city, h⟩ (k + 1)) F high)
    else 0
  | B, F, .fleaf q charges fcharges prices =>
    match fchargeLocs n fcharges with
    | some fch => gLeafBoundF U c t p lvl B F q (chargeFn n charges) fch (priceMu prices)
    | none => 0
  | B, F, .fbranch src dst k low high =>
    match Loc.ofCode? n src, Loc.ofCode? n dst with
    | some a, some b =>
      min (gTreeBoundF U c t p lvl priceMu B (F.atMost a b k) low)
        (gTreeBoundF U c t p lvl priceMu B (F.atLeast a b (k + 1)) high)
    | _, _ => 0

/-- **The bound of a tree with splits on the flights is a lower bound, on a flight graph**: let
every flight of `U` be a flight of `U'` that lasts at most as long, and `p ≥ 1`. Every feasible
plan of `U` whose makespan fits the level, whose landings are in `B` and whose numbers of flights
are in `F` costs at least the bound of the tree computed on `U'`. The two cases of a branch cover
the plans: a plan has at most `k` landings in the city (flights from `a` to `b`), or at least
`k + 1`. -/
theorem gTreeBoundF_le {U U' : FlightGraph n}
    (hU : ∀ a b δ, U.dur a b = some δ → ∃ δ', δ' ≤ δ ∧ U'.dur a b = some δ') (hp : 0 < p)
    {c : Fin n → ℕ} {lvl : Option ℕ} (priceMu : List (ℕ × ℕ × ℕ) → Loc n → Loc n → ℕ)
    {P : Plan n t p} (hP : GFeasible U P) (hM : FitsLevel lvl (planMakespan P)) :
    ∀ (T : SplitTree) (B : LandBox n) (F : FlightBox n), InBox B P → InFBox F P →
      gTreeBoundF U' c t p lvl priceMu B F T ≤ (planCost c P : WithTop ℕ)
  | .leaf q charges prices, B, F, hB, _ => by
    simp only [gTreeBoundF]
    exact gLeafBound_le hU hp hP hM hB
  | .branch city k low high, B, F, hB, hF => by
    simp only [gTreeBoundF]
    split_ifs with h
    · rcases Nat.lt_or_ge k (landCount ⟨city, h⟩ P) with hgt | hle
      · exact (min_le_right _ _).trans
          (gTreeBoundF_le hU hp priceMu hP hM high _ _ (hB.atLeast hgt) hF)
      · exact (min_le_left _ _).trans
          (gTreeBoundF_le hU hp priceMu hP hM low _ _ (hB.atMost hle) hF)
    · exact zero_le
  | .fleaf q charges fcharges prices, B, F, hB, hF => by
    simp only [gTreeBoundF]
    split
    · exact gLeafBoundF_le hU hp hP hM hB hF
    · exact zero_le
  | .fbranch src dst k low high, B, F, hB, hF => by
    simp only [gTreeBoundF]
    split
    · rename_i a b _ _
      rcases Nat.lt_or_ge k (flightCount a b P) with hgt | hle
      · exact (min_le_right _ _).trans
          (gTreeBoundF_le hU hp priceMu hP hM high _ _ hB (hF.atLeast hgt))
      · exact (min_le_left _ _).trans
          (gTreeBoundF_le hU hp priceMu hP hM low _ _ hB (hF.atMost hle))
    · exact zero_le

/-- **The bound of a tree on a flight graph**, in the box `B` at a level: the bound of the tree
in `B` and in the box on the flights of all plans (`gTreeBoundF`). For a tree without splits on
the flights: the bound of a leaf (`gLeafBound`), and for a branch on the city `x` at `k` the
smaller of the bounds of its two subtrees, the first in the box of the plans with at most `k`
landings in `x` and the second in that of the plans with at least `k + 1`. A branch that names no
city of the instance gives `0` (no bound). -/
def gTreeBound (U : FlightGraph n) (c : Fin n → ℕ) (t p : ℕ) (lvl : Option ℕ)
    (priceMu : List (ℕ × ℕ × ℕ) → Loc n → Loc n → ℕ) (B : LandBox n) (T : SplitTree) :
    WithTop ℕ :=
  gTreeBoundF U c t p lvl priceMu B (FlightBox.all n) T

/-- **A leaf: the bound of Theorem 8.17.** `gTreeBound` satisfies the equations that defined it
before the splits on the flights: on a tree made of leaves and branches on the cities it is the
same function. -/
theorem gTreeBound_leaf (U : FlightGraph n) (c : Fin n → ℕ) (t p : ℕ) (lvl : Option ℕ)
    (priceMu : List (ℕ × ℕ × ℕ) → Loc n → Loc n → ℕ) (B : LandBox n) (q : ℕ)
    (charges : List (ℕ × ℤ)) (prices : List (ℕ × ℕ × ℕ)) :
    gTreeBound U c t p lvl priceMu B (.leaf q charges prices) =
      gLeafBound U c t p lvl B q (chargeFn n charges) (priceMu prices) := rfl

/-- **A branch on a city: the bound of Theorem 8.17**, the smaller of the bounds of its two
subtrees in the boxes of the two cases (see `gTreeBound_leaf`). -/
theorem gTreeBound_branch (U : FlightGraph n) (c : Fin n → ℕ) (t p : ℕ) (lvl : Option ℕ)
    (priceMu : List (ℕ × ℕ × ℕ) → Loc n → Loc n → ℕ) (B : LandBox n) (city k : ℕ)
    (low high : SplitTree) :
    gTreeBound U c t p lvl priceMu B (.branch city k low high) =
      if h : city < n then
        min (gTreeBound U c t p lvl priceMu (B.atMost ⟨city, h⟩ k) low)
          (gTreeBound U c t p lvl priceMu (B.atLeast ⟨city, h⟩ (k + 1)) high)
      else 0 := rfl

/-- **The bound of a tree is a lower bound, on a flight graph**: let every flight of `U` be a
flight of `U'` that lasts at most as long, and `p ≥ 1`. Every feasible plan of `U` whose makespan
fits the level and whose landings are in the box costs at least the bound of the tree computed
on `U'`. The two cases of a branch cover the plans: a plan has at most `k` landings in the city
(flights from `a` to `b`), or at least `k + 1`. -/
theorem gTreeBound_le {U U' : FlightGraph n}
    (hU : ∀ a b δ, U.dur a b = some δ → ∃ δ', δ' ≤ δ ∧ U'.dur a b = some δ') (hp : 0 < p)
    {c : Fin n → ℕ} {lvl : Option ℕ} (priceMu : List (ℕ × ℕ × ℕ) → Loc n → Loc n → ℕ)
    {P : Plan n t p} (hP : GFeasible U P) (hM : FitsLevel lvl (planMakespan P)) :
    ∀ (T : SplitTree) (B : LandBox n), InBox B P →
      gTreeBound U' c t p lvl priceMu B T ≤ (planCost c P : WithTop ℕ) :=
  fun T B hB => gTreeBoundF_le hU hp priceMu hP hM T B _ hB (inFBox_all P)

/-- **The bound of a tree** in the box `B`: the bound of a leaf, and for a branch on the city
`x` at `k` the smaller of the bounds of its two subtrees, the first in the box of the plans with
at most `k` landings in `x` and the second in that of the plans with at least `k + 1`. A branch
that names no city of the instance gives `0` (no bound). It is `gTreeBound` on the flight graph
of `N`, at the level `M`. -/
def treeBound (N : Network n) (c : Fin n → ℕ) (t p M : ℕ) (priceMu : List (ℕ × ℕ × ℕ) →
    Loc n → Loc n → ℕ) (B : LandBox n) (T : SplitTree) : WithTop ℕ :=
  gTreeBound N.toGraph c t p (some M) priceMu B T

/-- **The bound of a tree is a lower bound** for the plans of its box. The two cases of a branch
cover them: a plan has at most `k` landings in the city, or at least `k + 1`. -/
theorem treeBound_le {N N' : Network n} (hd : N'.d = N.d) (hdb : N'.dbar = N.dbar)
    (hdc : ∀ i j, N'.dc i j ≤ N.dc i j) (hp : 0 < p) {c : Fin n → ℕ} {M : ℕ}
    (priceMu : List (ℕ × ℕ × ℕ) → Loc n → Loc n → ℕ) {P : Plan n t p} (hP : Feasible N P)
    (hM : planMakespan P ≤ M) (T : SplitTree) (B : LandBox n) (hB : InBox B P) :
    treeBound N' c t p M priceMu B T ≤ (planCost c P : WithTop ℕ) :=
  gTreeBound_le (Network.toGraph_le_of_dc_le hd hdb hdc) hp priceMu
    ((feasible_iff_gFeasible N P).mp hP) (fitsLevel_some.mpr hM) T B hB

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
