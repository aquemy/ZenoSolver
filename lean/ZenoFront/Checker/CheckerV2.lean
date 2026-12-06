/-
Copyright (c) 2026 Hother. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ZenoFront.Checker.Checker
public import ZenoFront.Bounds.BalancedBound
public import ZenoFront.Scheduled.SearchGap
public import ZenoFront.Scheduled.SchedMap
public import ZenoFront.Scheduled.DominationAll
public import ZenoFront.Scheduled.NSFront
public import ZenoFront.Aligned.Aligned
public import ZenoFront.Bounds.WorkBound
public import ZenoFront.Checker.PriceCheck

/-!
# The checker for certificate format v2 (non-symmetric instances)

Format v2 (`doc/certificate-format.md`, "Version 2") certifies fronts of instances whose
durations to `C_I` (`d`) and to `C_G` (`d̄`) may differ. Levels are full loads in units of the gcd
`g` of the weights, and a line `fastest <kind>` names the bound that rules out plans faster than
the first point.

This file verifies:

* `relaxed` (gaps and fastest point), with **no assumption**: Lemma R with the weight
  `2 min(d_i, d̄_i)` per landing (`Feasible.exists_relaxation_emin`); a segment starts and ends
  with hub flights, each lasting at least `min(d, d̄)` of its city;
* `roles` (gaps and fastest point), under schedulable domination: Corollary 5.4
  (`SchedDominated.exists_roleConfig`) and the role relaxation (`rolesBoundAt_le_totalCost`), at
  levels `⌊(M − 1)/g⌋` for the gcd `g` of all durations;
* `lagrangian μ` gaps, under schedulable domination: the decoupled per-plane bound at the listed
  multipliers (`LagData.value_le_totalCost`), over the representatives of the cities (`domRep3`);
* `balanced` (gaps and fastest point), under schedulable domination: the exact program over
  balanced role configurations (`BalData.value_le_totalCost`), rerun at the gap's level;
* `search` (gaps and fastest point), under schedulable domination: the exhaustive search over
  scheduled configurations of cost below the previous point's (`SearchData.closed_sound`), on the
  representatives, at the gap's level;
* `fastest closed` for symmetric durations, as in v1;
* `fastest work`, when the certificate lists `T` or `T+AL` (`Cert2.triAssumed`): the first
  makespan must be the work bound `W = ⌈(2t − p) · min_i (d_i + d̄_i) / p⌉` of Proposition 3.7,
  recomputed from the hub durations (`workBound`). It rules out faster plans on every network on
  which the work bound holds (`WorkBounded`, WorkBound.lean): under the hub triangles (T), the
  assumption that both tokens state on the central table, and under schedulable domination.
  `T` is the hub triangles without alignment; it gives no bound to the kinds above.
* `price level q μ` (gaps and fastest point), when the certificate lists `T` or `T+AL`: the price
  bound of Proposition 3.8 at the listed level (the gap's upper makespan minus one, or the first
  makespan minus one), denominator and prices, computed and checked on the least central table that
  (T) allows (`priceCostBound`, `priceFastOK`, PriceCheck.lean). It holds on every network where
  the price bound of that table holds (`Network.PriceBounded`): under (T), and under schedulable
  domination.

The other v2 kinds are parsed but given no bound here, so `check` rejects a certificate that
uses them: `forest`, and `odd`, the kind of the one-plane certificates, which
`Cert2.checkOdd` verifies (CheckerOnePlane.lean, Theorem 8.11).

**Schedulable domination** (`SchedDominated`, NSFront.lean) is the conclusion of Theorem 5.3:
every feasible plan gives a valid scheduled configuration with `2t − p` landings, taken among
the plan's, and closed form at most its makespan. The four kinds above use the central table
only through it, so each bound is stated once, under `SchedDominated`. A certificate gets these
bounds when it lists one of two assumptions (`Cert2.schedAssumed`):

* `A1-NS`, an assumption on the central table, which the certificate does not contain:
  Theorem 5.3 (`schedDominated_of_A1NS`) gives schedulable domination, also on instances with a
  city of `d = d̄ = 0`;
* `T+AL`, the hub triangles (T) (`Network.ATriHub2`), an assumption on the central table, for
  **aligned** durations, which the checker tests (`Cert2.aligned`, in `Cert2.headerOK`): a
  certificate that lists `T+AL` with a crossed pair of cities is rejected. Theorem 5.12
  (`schedDominated_of_aligned`) gives schedulable domination; the soundness theorem for these
  certificates, `Cert2.check_sound_aligned`, is in CheckerAligned.lean, which imports that
  theorem.

## Main results

* `ZenoFront.Cert2.check`: the checker.
* `ZenoFront.Cert2.aligned`, `ZenoFront.Cert2.aligned_iff`: the test of alignment, and what it
  decides.
* `ZenoFront.Cert2.relaxedWith_le`: the relaxed bound is a lower bound on the cost of every
  feasible plan faster than the gap's upper point, for any durations and central flights.
* `ZenoFront.Cert2.check_sound_of_workBounded`: if `check` accepts, the listed points are
  exactly the Pareto front of every feasible plan, for **every** table of central flight
  durations under which schedulable domination holds when the certificate lists `A1-NS` or
  `T+AL`, the work bound holds when its `fastest` kind is `work`, and the price bound of the
  least table holds when it uses `price`.
* `ZenoFront.Cert2.check_sound_of_schedDominated`: so for every table under which schedulable
  domination holds when the certificate lists `A1-NS` or `T+AL`, and which satisfies the hub
  triangles (T) when it lists `T`; for every table when it lists none of the three.
* `ZenoFront.Cert2.check_sound_A1NS`: so for every table satisfying (A1-NS), whatever the
  certificate lists.
* `ZenoFront.Cert2.check_sound`: for a certificate that does not list `T+AL`, for every table
  satisfying (A1-NS) when the certificate lists `A1-NS` and (T) when it lists `T`, with or
  without a city of `d = d̄ = 0`.
* `ZenoFront.Cert2.check_sound_work`: for a certificate that lists neither `A1-NS` nor `T+AL`,
  whose only bounds that read the central table are then `fastest work` and `price`: for every
  table satisfying the hub triangles through `C_I` or through `C_G`, and (T) if it uses `price`.
* `ZenoFront.Cert2.check_sound_work_hub2`: in particular for every table satisfying (T).
* `ZenoFront.Cert2.work_of_check`: an accepted certificate with `fastest work` and a first
  makespan other than `0` lists `T` or `T+AL`, and its first makespan is `W`.
* `ZenoFront.Cert2.aligned_of_check`, `ZenoFront.Cert2.check_eq_false_of_crossed`: an accepted
  certificate that lists `T+AL` has aligned durations; one with a crossed pair of cities is
  rejected.
* `ZenoFront.Cert2.priceWith_le`: the `price` bound of a gap is a lower bound on every network
  where the price bound of the least table holds.
* `ZenoFront.Cert2.price_of_check`, `ZenoFront.Cert2.fastest_price_of_check`: an accepted
  certificate with a `price` gap lists `T` or `T+AL`; one whose `fastest` kind is `price` and
  whose first makespan `M_1` is not `0` lists `T` or `T+AL`, with level `M_1 − 1`.
-/

@[expose] public section

namespace ZenoFront

open Finset

/-- A **tree of case splits** on the numbers of landings of a plan in the cities (the kind
`split`). A `branch city k low high` splits the plans by their number of landings in `city`
(`0`-based): at most `k` (`low`), or at least `k + 1` (`high`). A `leaf` closes its case by a
price bound with charges on the landings (Proposition 8.14): a denominator `q`, the charges
`(city, charge)` (`0`-based cities; a city not listed has charge `0`), and the prices
`(from, to, price)`, locations numbered by `Loc.code`. The case splits on the numbers of
flights: an `fbranch src dst k low high` splits the plans by their number of flights from `src`
to `dst` (locations numbered by `Loc.code`): at most `k` (`low`), or at least `k + 1` (`high`);
an `fleaf` is a `leaf` with charges `(from, to, charge)` on the flights as well (locations
numbered by `Loc.code`; charges of a flight listed twice add up). -/
inductive SplitTree where
  | leaf (q : ℕ) (charges : List (ℕ × ℤ)) (prices : List (ℕ × ℕ × ℕ))
  | branch (city k : ℕ) (low high : SplitTree)
  | fleaf (q : ℕ) (charges : List (ℕ × ℤ)) (fcharges : List (ℕ × ℕ × ℤ))
      (prices : List (ℕ × ℕ × ℕ))
  | fbranch (src dst k : ℕ) (low high : SplitTree)
  deriving DecidableEq, Repr

/-- The bound kinds of format v2: for the fastest point (`closed`, `relaxed`, `roles`,
`balanced`, `search`, `work`, `price`) and for the gaps (`relaxed`, `forest`, `roles`,
`lagrangian` with one multiplier per city, `balanced`, `search`, `price`). A `price` kind holds
its level, its denominator `q` and its prices `(from, to, price)`, locations numbered by
`Loc.code`. The kind `odd` (fastest point and gaps) is the bound of the one-plane certificates;
`Cert2.check` gives it no bound, and `Cert2.checkOdd` (CheckerOnePlane.lean) verifies it. The kind
`priceCentral` (`price-central` in the file; fastest point and gaps) is the price bound verified
on the central flights that the certificate lists; `Cert2.check` and `CentralCert.check` give it
no bound, and `CentralCert.checkPrice` (CheckerCentralPrice.lean) verifies it. The kind `split`
(gaps only) is a tree of case splits on the numbers of landings in the cities, each leaf closed by
a price bound with charges on the landings (Proposition 8.14); `Cert2.check`, `CentralCert.check`
and `CentralCert.checkPrice` give it no bound, and `CentralCert.checkSplit` (CheckerSplit.lean)
verifies it. -/
inductive Kind2 where
  | closed
  | relaxed
  | forest
  | roles
  | lagrangian (mu : List ℤ)
  | balanced
  | search
  | work
  | price (level q : ℕ) (prices : List (ℕ × ℕ × ℕ))
  | odd
  | priceCentral (level q : ℕ) (prices : List (ℕ × ℕ × ℕ))
  | split (level : ℕ) (tree : SplitTree)
  deriving DecidableEq, Repr

/-- The name of a kind, as in the file. -/
def Kind2.name : Kind2 → String
  | .closed => "closed"
  | .relaxed => "relaxed"
  | .forest => "forest"
  | .roles => "roles"
  | .lagrangian _ => "lagrangian"
  | .balanced => "balanced"
  | .search => "search"
  | .work => "work"
  | .price .. => "price"
  | .odd => "odd"
  | .priceCentral .. => "price-central"
  | .split .. => "split"

/-- Whether a kind is `price`. -/
def Kind2.isPrice : Kind2 → Bool
  | .price .. => true
  | _ => false

/-- A parsed certificate of format v2. -/
structure Cert2 where
  n : ℕ
  t : ℕ
  p : ℕ
  d : Fin n → ℕ
  dbar : Fin n → ℕ
  c : Fin n → ℕ
  assumptions : List String
  front : List (ℕ × ℕ)
  fastest : Kind2
  plans : List (Plan n t p)
  gaps : List Kind2

namespace Cert2

variable (C : Cert2)

/-- The number of landings of a front plan, `s = 2t − p`. -/
def s : ℕ := 2 * C.t - C.p

/-- The instance's flight network, with central flight durations `dc`. -/
def network (dc : Fin C.n → Fin C.n → ℕ) : Network C.n := ⟨C.d, C.dbar, dc⟩

/-- The weight of a landing in the relaxation: `2 min(d_i, d̄_i)`. -/
def weight (i : Fin C.n) : ℕ := 2 * min (C.d i) (C.dbar i)

/-- Whether the durations are symmetric. -/
def symmetric : Bool := decide (∀ i, C.d i = C.dbar i)

/-- Whether the durations are aligned (Definition 1.8): no pair of cities is crossed, that is,
`d̄ x ≤ d̄ y` or `d y ≤ d x` for all cities `x`, `y`. -/
def aligned : Bool := decide (∀ x y, C.dbar x ≤ C.dbar y ∨ C.d y ≤ C.d x)

/-- `aligned` decides `Network.Aligned`, which does not read the central table. -/
theorem aligned_iff (dc : Fin C.n → Fin C.n → ℕ) :
    C.aligned = true ↔ (C.network dc).Aligned := by
  simp only [aligned, decide_eq_true_eq]
  rfl

/-- Whether the certificate lists an assumption under which every feasible plan is dominated by a
scheduled configuration (`SchedDominated`): `A1-NS` (Theorem 5.3) or `T+AL` (Theorem 5.12: the
hub triangles (T), for aligned durations). The `roles`, `lagrangian`, `balanced` and `search`
bounds are given only then. -/
def schedAssumed : Bool := C.assumptions.contains "A1-NS" || C.assumptions.contains "T+AL"

/-- Whether the certificate lists an assumption that states the hub triangles (T) on the central
table: `T`, or `T+AL` ((T), for aligned durations). The `work` bound on the fastest point is
given only then. `T` alone asks nothing of the durations, so the checker has nothing to test. -/
def triAssumed : Bool := C.assumptions.contains "T" || C.assumptions.contains "T+AL"

/-- The header: `1 ≤ n`, `1 ≤ p ≤ t`, assumption `S` listed only for symmetric durations, and
assumption `T+AL` listed only for aligned durations. -/
def headerOK : Bool :=
  decide (1 ≤ C.n) && decide (1 ≤ C.p) && decide (C.p ≤ C.t) &&
    (!C.assumptions.contains "S" || C.symmetric) &&
    (!C.assumptions.contains "T+AL" || C.aligned)

/-- Obligation 1: one plan per point, each feasible with the point's cost and makespan. -/
def plansOK : Bool :=
  decide (C.plans.length = C.front.length) &&
    (C.plans.zip C.front).all fun x => planOK C.d C.dbar x.1 &&
      decide (planCost C.c x.1 = x.2.1) && decide (planMakespan x.1 = x.2.2)

/-- Obligation 4: the last cost is `s · c_min`. -/
def lastOK : Bool :=
  match C.front.getLast? with
  | some x => decide (x.1 = C.s * minOf C.c)
  | none => false

/-- The relaxed bound below a point of makespan `M`: level `⌊(M − 1)/g⌋`, read from `table`. -/
def relaxedWith (scale Tmax : ℕ) (table : Array (Array (WithTop ℕ))) (M : ℕ) : WithTop ℕ :=
  relaxedBoundAt C.p C.s Tmax table ((M - 1) / scale)

/-- The highest level of the certificate, for the scale `g`. -/
def maxLevel (scale : ℕ) : ℕ := (C.front.map fun x => (x.2 - 1) / scale).foldr max 0

/-- The representatives of the cities (`domRep3`): among the cities the C++ reduction keeps. -/
def reps3 : List (Fin C.n) := repList3 C.d C.dbar C.c

/-- The scale of the role bounds: the gcd of the durations `d` and `d̄` of the representatives,
as in the C++ checker. -/
def rolesScale : ℕ :=
  durationScale fun i => if i ∈ C.reps3 then Nat.gcd (C.d i) (C.dbar i) else 0

/-- A weight above every budget of the role tables, for the cities that are not
representatives: they never fit. -/
def bigW : ℕ := C.p * C.maxLevel C.rolesScale + 1

/-- The scaled `d` of a representative, `bigW` for the other cities. -/
def dR (i : Fin C.n) : ℕ := if i ∈ C.reps3 then C.d i / C.rolesScale else C.bigW

/-- The scaled `d̄` of a representative, `bigW` for the other cities. -/
def dbR (i : Fin C.n) : ℕ := if i ∈ C.reps3 then C.dbar i / C.rolesScale else C.bigW

/-- The `roles` bound below a point of makespan `M`, on durations scaled by `g = rolesScale`
(`dR`, `dbR`), at level `⌊(M − 1)/g⌋`; `0` (no bound) unless assumption `A1-NS` or `T+AL` is
listed. -/
def rolesWith (dR dbR : Fin C.n → ℕ) : ℕ → WithTop ℕ :=
  if C.schedAssumed then
    let TmaxR := C.maxLevel C.rolesScale
    let L := roleLayers dR dbR C.c TmaxR C.s
    let F := oneplaneTable (fillW dR dbR) C.c (C.p * TmaxR) C.s
    fun M => rolesBoundAt C.p C.s TmaxR L F ((M - 1) / C.rolesScale)
  else fun _ => 0

/-- The Lagrangian data at the level of `M`, on scaled durations `dR`, `dbR`, for multipliers
`mu` (one per city). -/
def lagData (dR dbR : Fin C.n → ℕ) (mu : List ℤ) (M : ℕ) : LagData C.n :=
  ⟨fillW dR dbR, fun i => 2 * dR i, fun i => 2 * dbR i, C.c, fun i => mu.getD i 0,
    repList3 C.d C.dbar C.c, (M - 1) / C.rolesScale⟩

/-- The `lagrangian` bound below a point of makespan `M`; `0` (no bound) unless assumption
`A1-NS` or `T+AL` is listed. -/
def lagWith (dR dbR : Fin C.n → ℕ) (mu : List ℤ) (M : ℕ) : WithTop ℕ :=
  if C.schedAssumed then toNatTop ((C.lagData dR dbR mu M).value C.p C.s)
  else 0

/-- The cost of the last point faster than `M` (`⊤` if there is none): a `search` or `balanced`
gap below the point of makespan `M` rules out plans cheaper than it. -/
def prevCost (M : ℕ) : WithTop ℕ :=
  ((C.front.filter fun x => x.2 < M).getLast?.map fun x => (x.1 : WithTop ℕ)).getD ⊤

/-- The `balanced` program at the level of `M`, on scaled durations `dR`, `dbR`, with the crossing
table `F` (columns `0, …, p · TmaxR`). -/
def balData (dR dbR : Fin C.n → ℕ) (F : Array (Array (WithTop ℕ))) (M : ℕ) : BalData C.n :=
  ⟨fun i => 2 * dR i, fun i => 2 * dbR i, C.c, fun r τ => (F.getD r #[]).getD τ ⊤,
    (M - 1) / C.rolesScale, C.t - C.p, C.s⟩

/-- The `balanced` bound below a point of makespan `M`; `0` (no bound) unless assumption `A1-NS`
or `T+AL` is listed, or above the highest level. The program is pruned at the previous point's
cost `t` (`prevCost`, `⊤` below the fastest point): a gap only needs to know that no configuration
is cheaper than `t`, so the bound is the pruned value capped at `t`. -/
def balWith (dR dbR : Fin C.n → ℕ) : ℕ → WithTop ℕ :=
  if C.schedAssumed then
    let TmaxR := C.maxLevel C.rolesScale
    let F := oneplaneTable (fillW dR dbR) C.c (C.p * TmaxR) C.s
    fun M => if (M - 1) / C.rolesScale ≤ TmaxR then
      min ((C.balData dR dbR F M).valueBelow (C.prevCost M) C.p) (C.prevCost M) else 0
  else fun _ => 0

/-- The exhaustive search below a point of makespan `M`, for plans of cost below `cost`, on the
scaled durations `dR`, `dbR` of the representatives. -/
def searchDataWith (dR dbR : Fin C.n → ℕ) (cost : WithTop ℕ) (M : ℕ) : SearchData C.n :=
  ⟨dR, dbR, C.c, C.p, C.s, (M - 1) / C.rolesScale, cost⟩

/-- The exhaustive search of a `search` gap (or of `fastest search`, with no cost bound) below a
point of makespan `M`, on the representatives' scaled durations. -/
def searchData (cost : WithTop ℕ) (M : ℕ) : SearchData C.n := C.searchDataWith C.dR C.dbR cost M

/-- The `search` bound below a point of makespan `M`: the previous point's cost if the search
finds no configuration cheaper than it with a schedule faster than `M`; `0` (no bound) unless
assumption `A1-NS` or `T+AL` is listed. -/
def searchWith (dR dbR : Fin C.n → ℕ) (M : ℕ) : WithTop ℕ :=
  if C.schedAssumed then
    if (C.searchDataWith dR dbR (C.prevCost M) M).closed then C.prevCost M else 0
  else 0

/-- The network on which the `price` bounds are computed and checked: the certificate's hub
durations and the least central table that (T) allows. It is `(C.network dc).triLower` for every
central table `dc` (`priceNet_eq`). -/
def priceNet : Network C.n := (C.network fun _ _ => 0).triLower

theorem priceNet_eq (dc : Fin C.n → Fin C.n → ℕ) : C.priceNet = (C.network dc).triLower := rfl

/-- The prices of a `price` kind, as a function of the flights. -/
def priceMu (prices : List (ℕ × ℕ × ℕ)) : Loc C.n → Loc C.n → ℕ :=
  priceOf (priceArray C.n prices)

/-- The `price` bound below a point of makespan `M`: if the certificate lists `T` or `T+AL` and
the level is `M − 1`, the cost bound of Proposition 3.8 computed and checked on `priceNet`
(`priceCostBound`); `0` (no bound) otherwise. -/
def priceWith (level q : ℕ) (prices : List (ℕ × ℕ × ℕ)) (M : ℕ) : WithTop ℕ :=
  if C.triAssumed && level + 1 == M then
    priceCostBound C.priceNet C.c C.t C.p q level (C.priceMu prices)
  else 0

/-- Whether the certificate uses the kind `price`, for its fastest point or for a gap. -/
def usesPrice : Bool := C.fastest.isPrice || C.gaps.any Kind2.isPrice

/-- The bound named by a kind; `0` (no bound) for the kinds this checker does not verify. -/
def boundWith (scale Tmax : ℕ) (table : Array (Array (WithTop ℕ))) (rolesB : ℕ → WithTop ℕ)
    (lagB : List ℤ → ℕ → WithTop ℕ) (balB : ℕ → WithTop ℕ) (searchB : ℕ → WithTop ℕ) :
    Kind2 → ℕ → WithTop ℕ
  | .relaxed => C.relaxedWith scale Tmax table
  | .roles => rolesB
  | .lagrangian mu => lagB mu
  | .balanced => balB
  | .search => searchB
  | .price level q prices => C.priceWith level q prices
  | _ => fun _ => 0

/-- Obligation 2: nothing is faster than the first point. `closed` is v1's closed form
(symmetric durations only); `relaxed` requires the relaxed bound at the first point's level to be
infinite; `work` requires the first makespan to be the work bound `W` of Proposition 3.7
(`workBound`, computed from the hub durations), and `T` or `T+AL` to be listed; `price` requires
`T` or `T+AL` to be listed, the level to be the first makespan minus one, and the infeasibility
check of Proposition 3.8 to pass on `priceNet` (`priceFastOK`). -/
def fastestOK (bound : Kind2 → ℕ → WithTop ℕ) : Bool :=
  match C.front.head? with
  | none => false
  | some x =>
    -- No plan is faster than makespan `0` (an instance with a city of `d = d̄ = 0`).
    decide (x.2 = 0) || match C.fastest with
    | .closed => C.symmetric && decide (x.2 = 2 * minOf C.d * ((C.s + C.p - 1) / C.p))
    | .relaxed => decide (bound .relaxed x.2 = ⊤)
    | .roles => decide (bound .roles x.2 = ⊤)
    | .balanced => decide (bound .balanced x.2 = ⊤)
    | .search => decide (bound .search x.2 = ⊤)
    | .work => C.triAssumed && decide (x.2 = workBound C.d C.dbar C.t C.p)
    | .price level q prices => C.triAssumed && decide (level + 1 = x.2) &&
        priceFastOK C.priceNet C.t C.p q level (C.priceMu prices)
    | _ => false

/-- Obligations 2 and 3, with the scale, the top level and the one-plane table computed once. -/
def boundsCheck : Bool :=
  let scale := durationScale C.weight
  let Tmax := C.maxLevel scale
  let wArr := Array.ofFn (n := C.n) fun i => C.weight i / scale
  let wS : Fin C.n → ℕ := fun i => wArr.getD i 0
  let dArr := Array.ofFn (n := C.n) C.dR
  let dbArr := Array.ofFn (n := C.n) C.dbR
  let bound := C.boundWith scale Tmax (oneplaneTable wS C.c Tmax C.s)
    (C.rolesWith (fun i => dArr.getD i 0) (fun i => dbArr.getD i 0))
    (C.lagWith (fun i => dArr.getD i 0) (fun i => dbArr.getD i 0))
    (C.balWith (fun i => dArr.getD i 0) (fun i => dbArr.getD i 0))
    (C.searchWith (fun i => dArr.getD i 0) (fun i => dbArr.getD i 0))
  C.fastestOK bound && gapsOK bound C.front C.gaps

/-- The bounds of the checker, as specified. -/
def bound : Kind2 → ℕ → WithTop ℕ :=
  C.boundWith (durationScale C.weight) (C.maxLevel (durationScale C.weight))
    (oneplaneTable (scaledDurations C.weight) C.c (C.maxLevel (durationScale C.weight)) C.s)
    (C.rolesWith C.dR C.dbR) (C.lagWith C.dR C.dbR) (C.balWith C.dR C.dbR)
    (C.searchWith C.dR C.dbR)

theorem boundsCheck_eq : C.boundsCheck = (C.fastestOK C.bound && gapsOK C.bound C.front C.gaps) := by
  have hwS : (fun i : Fin C.n => (Array.ofFn (n := C.n) fun i =>
      C.weight i / durationScale C.weight).getD i 0) = scaledDurations C.weight := by
    funext i
    simp [Array.getD_eq_getD_getElem?, scaledDurations]
  have hd : (fun i : Fin C.n => (Array.ofFn (n := C.n) C.dR).getD i 0) = C.dR := by
    funext i
    simp [Array.getD_eq_getD_getElem?]
  have hdb : (fun i : Fin C.n => (Array.ofFn (n := C.n) C.dbR).getD i 0) = C.dbR := by
    funext i
    simp [Array.getD_eq_getD_getElem?]
  simp only [boundsCheck]
  rw [hwS, hd, hdb]
  rfl

/-- **The v2 checker.** -/
def check : Bool :=
  C.headerOK && strictlyMonotone C.front && C.plansOK && C.lastOK && C.boundsCheck

theorem load_weight (dc : Fin C.n → Fin C.n → ℕ) (Y : Multiset (Fin C.n)) :
    load C.weight Y = 2 * load (C.network dc).emin Y := by
  simp only [load]
  rw [← Multiset.sum_map_mul_left]
  rfl

/-- **The relaxed bound is a lower bound**, for any durations and any central flights: a
feasible plan with makespan below `M` costs at least the relaxed bound at the level of `M`. -/
theorem relaxedWith_le {dc : Fin C.n → Fin C.n → ℕ} (hpt : C.p ≤ C.t) (Tmax : ℕ)
    {P : Plan C.n C.t C.p} (hP : Feasible (C.network dc) P) {M : ℕ} (hM : planMakespan P < M) :
    C.relaxedWith (durationScale C.weight) Tmax
      (oneplaneTable (scaledDurations C.weight) C.c Tmax C.s) M ≤ (planCost C.c P : WithTop ℕ) := by
  obtain ⟨Y, hpos, hsize, hload, hcost⟩ := hP.exists_relaxation_emin C.c hpt
  refine (relaxedBoundAt_le_totalCost (scaledDurations C.weight) C.c Y hpos hsize
    fun k => ?_).trans (WithTop.coe_le_coe.mpr hcost)
  apply load_scaled_le_of_load_le
  rw [C.load_weight dc]
  have := hload k
  omega

theorem load_eq_mul_of_mem {f f' : Fin C.n → ℕ} {g : ℕ} {Y : Multiset (Fin C.n)}
    (h : ∀ i ∈ Y, f i = g * f' i) : load f Y = g * load f' Y := by
  simp only [load]
  rw [← Multiset.sum_map_mul_left]
  congr 1
  exact Multiset.map_congr rfl h

theorem rolesScale_pos : 0 < C.rolesScale := durationScale_pos _

theorem rolesScale_dvd_gcd {i : Fin C.n} (hi : i ∈ C.reps3) :
    C.rolesScale ∣ Nat.gcd (C.d i) (C.dbar i) := by
  have := durationScale_dvd (fun i => if i ∈ C.reps3 then Nat.gcd (C.d i) (C.dbar i) else 0) i
  simp only [hi, ite_true] at this
  exact this

theorem d_eq_mul {i : Fin C.n} (hi : i ∈ C.reps3) : C.d i = C.rolesScale * C.dR i := by
  rw [dR, ite_eq_left hi, Nat.mul_div_cancel' ((C.rolesScale_dvd_gcd hi).trans (Nat.gcd_dvd_left _ _))]

theorem dbar_eq_mul {i : Fin C.n} (hi : i ∈ C.reps3) : C.dbar i = C.rolesScale * C.dbR i := by
  rw [dbR, ite_eq_left hi,
    Nat.mul_div_cancel' ((C.rolesScale_dvd_gcd hi).trans (Nat.gcd_dvd_right _ _))]

/-- The role load in units of `rolesScale`, for a configuration on representatives. -/
theorem roleLoad_scaled {dc : Fin C.n → Fin C.n → ℕ} (cfg : RoleConfig C.n C.p)
    (hcfg : ∀ k, ∀ i ∈ cfg.groups k, i ∈ C.reps3) (k : Fin C.p) :
    cfg.roleLoad (C.network dc) k = C.rolesScale * cfg.roleLoad ⟨C.dR, C.dbR, dc⟩ k := by
  have hmem : ∀ i ∈ cfg.drop k + cfg.pick k + cfg.cross k, i ∈ C.reps3 := hcfg k
  unfold RoleConfig.roleLoad
  simp only [network]
  rw [C.load_eq_mul_of_mem (f' := C.dR) (g := C.rolesScale) (Y := cfg.drop k)
      fun i hi => C.d_eq_mul (hmem i (by simp [hi])),
    C.load_eq_mul_of_mem (f' := C.dbR) (g := C.rolesScale) (Y := cfg.pick k)
      fun i hi => C.dbar_eq_mul (hmem i (by simp [hi])),
    C.load_eq_mul_of_mem (f' := C.dR) (g := C.rolesScale) (Y := cfg.cross k)
      fun i hi => C.d_eq_mul (hmem i (by simp [hi])),
    C.load_eq_mul_of_mem (f' := C.dbR) (g := C.rolesScale) (Y := cfg.cross k)
      fun i hi => C.dbar_eq_mul (hmem i (by simp [hi]))]
  ring

/-- Corollary 5.4 under schedulable domination, then the configuration mapped to representatives,
with role loads in units of `rolesScale` at most the level of `M`. -/
theorem exists_repConfig {dc : Fin C.n → Fin C.n → ℕ}
    (hD : SchedDominated (C.network dc) C.t C.p) {P : Plan C.n C.t C.p}
    (hP : Feasible (C.network dc) P) {M : ℕ} (hM : planMakespan P < M) :
    ∃ cfg : RoleConfig C.n C.p, size cfg.groups = C.s ∧
      totalCost C.c cfg.groups ≤ planCost C.c P ∧
      (∀ k, ∀ i ∈ cfg.groups k, i ∈ C.reps3) ∧
      ∀ k, cfg.roleLoad ⟨C.dR, C.dbR, dc⟩ k ≤ (M - 1) / C.rolesScale := by
  obtain ⟨cfg, hsize, -, hcost', hload⟩ := hD.exists_roleConfig hP
  have hcost := hcost' C.c
  have hrep := domRep3_le C.d C.dbar C.c
  have hcfg : ∀ k, ∀ i ∈ (cfg.map (domRep3 C.d C.dbar C.c)).groups k, i ∈ C.reps3 :=
    fun k i hi => by
      obtain ⟨j, rfl⟩ := cfg.mem_map_groups _ hi
      exact domRep3_mem C.d C.dbar C.c j
  refine ⟨cfg.map (domRep3 C.d C.dbar C.c), by rw [RoleConfig.size_map, hsize]; rfl,
    (cfg.totalCost_map_le C.c fun i => (hrep i).2.2).trans hcost, hcfg, fun k => ?_⟩
  have h₁ := cfg.roleLoad_map_le (C.network dc) (rep := domRep3 C.d C.dbar C.c)
    (fun i => (hrep i).1) (fun i => (hrep i).2.1) k
  have e := C.roleLoad_scaled (dc := dc) _ hcfg k
  rw [Nat.le_div_iff_mul_le C.rolesScale_pos, mul_comm]
  have := hload k
  omega

/-- **The `roles` bound is a lower bound** under schedulable domination: a feasible plan with
makespan below `M` costs at least the bound at the level of `M`. -/
theorem rolesWith_le {dc : Fin C.n → Fin C.n → ℕ}
    (hD : C.schedAssumed = true → SchedDominated (C.network dc) C.t C.p) {P : Plan C.n C.t C.p}
    (hP : Feasible (C.network dc) P) {M : ℕ} (hM : planMakespan P < M) :
    C.rolesWith C.dR C.dbR M ≤ (planCost C.c P : WithTop ℕ) := by
  unfold rolesWith
  split_ifs with hlist
  · obtain ⟨cfg, hsize, hcost, -, hload⟩ := C.exists_repConfig (hD hlist) hP hM
    exact (rolesBoundAt_le_totalCost _ _ C.c dc cfg hsize hload).trans
      (WithTop.coe_le_coe.mpr hcost)
  · exact zero_le

/-- **The `lagrangian` bound is a lower bound** under schedulable domination, for every
multiplier. -/
theorem lagWith_le {dc : Fin C.n → Fin C.n → ℕ}
    (hD : C.schedAssumed = true → SchedDominated (C.network dc) C.t C.p) (mu : List ℤ)
    {P : Plan C.n C.t C.p} (hP : Feasible (C.network dc) P) {M : ℕ} (hM : planMakespan P < M) :
    C.lagWith C.dR C.dbR mu M ≤ (planCost C.c P : WithTop ℕ) := by
  unfold lagWith
  split_ifs with hlist
  · obtain ⟨cfg, hsize, hcost, hcfg, hload⟩ := C.exists_repConfig (hD hlist) hP hM
    have hv := (C.lagData C.dR C.dbR mu M).value_le_totalCost cfg (fun k i hi => hcfg k i hi)
      (fun k => by
        have := hload k
        simp only [lagData, RoleConfig.roleLoad] at this ⊢
        have e₀ : load (fillW C.dR C.dbR) (cfg.cross k) =
            load C.dR (cfg.cross k) + load C.dbR (cfg.cross k) := load_add_fun _ _ _
        have e₁ : load (fun i => 2 * C.dR i) (cfg.drop k) = 2 * load C.dR (cfg.drop k) := by
          simp only [load]; rw [Multiset.sum_map_mul_left]
        have e₂ : load (fun i => 2 * C.dbR i) (cfg.pick k) = 2 * load C.dbR (cfg.pick k) := by
          simp only [load]; rw [Multiset.sum_map_mul_left]
        omega)
    rw [hsize] at hv
    exact (toNatTop_le hv).trans (WithTop.coe_le_coe.mpr hcost)
  · exact zero_le

/-- **The `balanced` bound is a lower bound** under schedulable domination. -/
theorem balWith_le {dc : Fin C.n → Fin C.n → ℕ}
    (hD : C.schedAssumed = true → SchedDominated (C.network dc) C.t C.p) (hp : 1 ≤ C.p)
    (hpt : C.p ≤ C.t) {P : Plan C.n C.t C.p}
    (hP : Feasible (C.network dc) P) {M : ℕ} (hM : planMakespan P < M) :
    C.balWith C.dR C.dbR M ≤ (planCost C.c P : WithTop ℕ) := by
  unfold balWith
  split_ifs with hlist
  · dsimp only
    split_ifs with hT
    · obtain ⟨cfg, hsize, hcost, -, hload⟩ := C.exists_repConfig (hD hlist) hP hM
      have hTmax : C.maxLevel C.rolesScale ≤ C.p * C.maxLevel C.rolesScale :=
        Nat.le_mul_of_pos_left _ hp
      refine le_trans ?_ (WithTop.coe_le_coe.mpr hcost)
      -- A configuration cheaper than the target survives the pruning; otherwise the cap suffices.
      by_cases hlt : (totalCost C.c cfg.groups : WithTop ℕ) < C.prevCost M
      · refine (min_le_left _ _).trans ((C.balData C.dR C.dbR _ M).valueBelow_le_totalCost C.dR C.dbR
          dc rfl rfl (by simp only [balData, s]; omega) (fun r τ Y hY hr hτ hYl => ?_) cfg hsize hload
          _ hlt)
        simp only [balData] at hr hτ ⊢
        rw [oneplaneTable_getD (fillW C.dR C.dbR) C.c hr (by omega)]
        exact oneplane_le_cost hY hYl
      · exact (min_le_right _ _).trans (not_lt.mp hlt)
    · exact zero_le
  · exact zero_le

/-- **The `search` bound is a lower bound** under schedulable domination: if the search below
`M` finds no configuration cheaper than `C'` (the previous point's cost) with a schedule faster
than `M`, every feasible plan with makespan below `M` costs at least `C'`. Schedulable
domination turns the plan into a valid scheduled configuration with `s` landings, cost at most
the plan's and closed form at most its makespan; on the representatives, in units of
`rolesScale`, its closed form is at most the level of `M`, which the search rules out. -/
theorem searchWith_le {dc : Fin C.n → Fin C.n → ℕ}
    (hD : C.schedAssumed = true → SchedDominated (C.network dc) C.t C.p) {P : Plan C.n C.t C.p}
    (hP : Feasible (C.network dc) P) {M : ℕ} (hM : planMakespan P < M) :
    C.searchWith C.dR C.dbR M ≤ (planCost C.c P : WithTop ℕ) := by
  unfold searchWith
  split_ifs with hlist hclosed
  · by_contra hlt
    push Not at hlt
    obtain ⟨S, hS, hsize, -, hcost', htmpl⟩ := hD hlist hP
    have hcost := hcost' C.c
    set rep := domRep3 C.d C.dbar C.c with hrep
    have hreple := domRep3_le C.d C.dbar C.c
    have hS' := hS.map rep
    have hcost' : ((S.map rep).cost C.c : WithTop ℕ) < (C.searchDataWith C.dR C.dbR
        (C.prevCost M) M).C :=
      lt_of_le_of_lt (WithTop.coe_le_coe.mpr ((S.cost_map_le C.c fun i => (hreple i).2.2).trans
        hcost)) hlt
    have hlo := SearchData.closed_sound _ hclosed (S.map rep) hS' (Sched.size_map.trans hsize)
      hcost'
    have hscale : C.rolesScale * (S.map rep).tmpl C.dR C.dbR ≤ (S.map rep).tmpl C.d C.dbar :=
      Sched.mul_tmpl_map_le C.rolesScale_pos (fun i => C.d_eq_mul (domRep3_mem _ _ _ i))
        (fun i => C.dbar_eq_mul (domRep3_mem _ _ _ i))
    have hmap := S.tmpl_map_le (rep := rep) C.d C.dbar (fun i => (hreple i).1)
      (fun i => (hreple i).2.1)
    have htmpl' : S.tmpl C.d C.dbar < M := lt_of_le_of_lt htmpl hM
    simp only [searchDataWith] at hlo
    have h₁ : C.rolesScale * (S.map rep).tmpl C.dR C.dbR ≤ M - 1 := by
      change S.tmpl (C.network dc).d (C.network dc).dbar < M at htmpl'
      simp only [network] at htmpl'
      omega
    have h₂ : (S.map rep).tmpl C.dR C.dbR ≤ (M - 1) / C.rolesScale :=
      (Nat.le_div_iff_mul_le C.rolesScale_pos).mpr (by rw [mul_comm]; exact h₁)
    omega
  · exact zero_le
  · exact zero_le

/-- An accepted certificate has `p ≤ t`. -/
theorem le_of_check (h : C.check = true) : C.p ≤ C.t := by
  simp only [check, headerOK, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.1.1.1.2

/-- **The checker tests alignment.** An accepted certificate that lists `T+AL` has aligned
durations: `check` rejects a certificate that lists `T+AL` with a crossed pair of cities. -/
theorem aligned_of_check (h : C.check = true) (hAL : C.assumptions.contains "T+AL" = true) :
    C.aligned = true := by
  simp only [check, headerOK, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  rcases h.1.1.1.1.2 with hno | hal
  · rw [hAL] at hno
    exact absurd hno (by decide)
  · exact hal

/-- **The checker rejects crossed durations.** A certificate that lists `T+AL` and has a crossed
pair of cities, `d x < d y` and `d̄ y < d̄ x`, is rejected. -/
theorem check_eq_false_of_crossed (hAL : C.assumptions.contains "T+AL" = true) {x y : Fin C.n}
    (hd : C.d x < C.d y) (hdb : C.dbar y < C.dbar x) : C.check = false := by
  by_contra h
  have hal := C.aligned_of_check (Bool.not_eq_false _ ▸ h) hAL
  simp only [aligned, decide_eq_true_eq] at hal
  rcases hal x y with h' | h' <;> omega

/-- **The `work` kind.** An accepted certificate whose `fastest` kind is `work` and whose first
makespan is not `0` lists `T` or `T+AL`, and its first makespan is the work bound `W`. -/
theorem work_of_check (h : C.check = true) (hw : C.fastest = .work) :
    ∀ x ∈ C.front.head?, x.2 = 0 ∨
      (C.triAssumed = true ∧ x.2 = workBound C.d C.dbar C.t C.p) := by
  intro x hx
  simp only [check, Bool.and_eq_true] at h
  obtain ⟨-, hbounds⟩ := h
  rw [boundsCheck_eq, Bool.and_eq_true] at hbounds
  obtain ⟨hfast, -⟩ := hbounds
  rw [Option.mem_def] at hx
  simp only [fastestOK, hx, hw, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hfast
  exact hfast

/-- **The `price` bound is a lower bound** on every network where the price bound of the least
table holds (`Network.PriceBounded`: under (T), and under schedulable domination): a feasible
plan with makespan below `M` costs at least the bound below `M`. -/
theorem priceWith_le {dc : Fin C.n → Fin C.n → ℕ}
    (hPr : C.triAssumed = true → (C.network dc).PriceBounded C.t C.p) (hp : 0 < C.p)
    (level q : ℕ) (prices : List (ℕ × ℕ × ℕ)) {P : Plan C.n C.t C.p}
    (hP : Feasible (C.network dc) P) {M : ℕ} (hM : planMakespan P < M) :
    C.priceWith level q prices M ≤ (planCost C.c P : WithTop ℕ) := by
  unfold priceWith
  split_ifs with hif
  · simp only [Bool.and_eq_true, beq_iff_eq] at hif
    rw [C.priceNet_eq dc]
    exact priceCostBound_le (hPr hif.1) hp hP (by omega)
  · exact zero_le

/-- Along a strictly monotone list accepted by `gapsOK`, every bound named for a gap is positive
at the makespan of the gap's upper point: it is at least the cost of the point before, which
exceeds the cost of the point after. -/
theorem pos_of_gapsOK {κ : Type} (bound : κ → ℕ → WithTop ℕ) :
    ∀ (F : List (ℕ × ℕ)) (gs : List κ), gapsOK bound F gs = true → strictlyMonotone F = true →
      ∀ g ∈ gs, ∃ M, 0 < bound g M
  | [], _, h, _ => by simp [gapsOK] at h
  | [_], [], _, _ => by simp
  | [_], _ :: _, h, _ => by simp [gapsOK] at h
  | _ :: _ :: _, [], h, _ => by simp [gapsOK] at h
  | x :: z :: rest, g :: gs, h, hm => by
    simp only [gapsOK, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [strictlyMonotone, Bool.and_eq_true, decide_eq_true_eq] at hm
    intro g' hg'
    rcases List.mem_cons.mp hg' with rfl | hg'
    · refine ⟨z.2, lt_of_lt_of_le ?_ h.1⟩
      have : 0 < x.1 := by omega
      exact_mod_cast this
    · exact pos_of_gapsOK bound (z :: rest) gs h.2 hm.2 g' hg'

/-- **The `price` kind needs (T), gaps.** An accepted certificate with a `price` gap lists `T` or
`T+AL`: otherwise the gap's bound is `0`, below the cost of the point before the gap. -/
theorem price_of_check (h : C.check = true) {level q : ℕ} {prices : List (ℕ × ℕ × ℕ)}
    (hg : Kind2.price level q prices ∈ C.gaps) : C.triAssumed = true := by
  simp only [check, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨-, hmono⟩, -⟩, -⟩, hbounds⟩ := h
  rw [boundsCheck_eq, Bool.and_eq_true] at hbounds
  obtain ⟨M, hM⟩ := pos_of_gapsOK C.bound C.front C.gaps hbounds.2 hmono _ hg
  by_contra hno
  rw [Bool.not_eq_true] at hno
  simp [bound, boundWith, priceWith, hno] at hM

/-- **The `price` kind needs (T), fastest point.** An accepted certificate whose `fastest` kind is
`price` and whose first makespan `M_1` is not `0` lists `T` or `T+AL`, and its level is
`M_1 − 1`. -/
theorem fastest_price_of_check (h : C.check = true) {level q : ℕ}
    {prices : List (ℕ × ℕ × ℕ)} (hk : C.fastest = .price level q prices) :
    ∀ x ∈ C.front.head?, x.2 = 0 ∨ (C.triAssumed = true ∧ level + 1 = x.2) := by
  intro x hx
  simp only [check, Bool.and_eq_true] at h
  obtain ⟨-, hbounds⟩ := h
  rw [boundsCheck_eq, Bool.and_eq_true] at hbounds
  obtain ⟨hfast, -⟩ := hbounds
  rw [Option.mem_def] at hx
  simp only [fastestOK, hx, hk, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hfast
  rcases hfast with h0 | ⟨⟨ht, hl⟩, -⟩
  · exact .inl h0
  · exact .inr ⟨ht, hl⟩

/-- **Every bound of the checker is a lower bound**: on a table `dc` under which the bound's
assumption holds (schedulable domination for `roles`, `lagrangian`, `balanced` and `search`, the
price bound of the least table for `price`), a feasible plan with makespan below `M` costs at
least the bound named by `g` below `M`. The kinds the checker does not verify have the bound
`0`. -/
theorem bound_le (hp : 1 ≤ C.p) (hpt : C.p ≤ C.t) {dc : Fin C.n → Fin C.n → ℕ}
    (hD : C.schedAssumed = true → SchedDominated (C.network dc) C.t C.p) (g : Kind2)
    (hPr : g.isPrice = true → C.triAssumed = true → (C.network dc).PriceBounded C.t C.p)
    {P : Plan C.n C.t C.p} (hP : Feasible (C.network dc) P) {M : ℕ} (hM : planMakespan P < M) :
    C.bound g M ≤ (planCost C.c P : WithTop ℕ) := by
  cases g with
  | relaxed => exact C.relaxedWith_le hpt _ hP hM
  | roles => exact C.rolesWith_le hD hP hM
  | lagrangian mu => exact C.lagWith_le hD mu hP hM
  | balanced => exact C.balWith_le hD hp hpt hP hM
  | search => exact C.searchWith_le hD hP hM
  | price level q prices =>
    exact C.priceWith_le (hPr rfl) hp level q prices hP hM
  | _ => exact bot_le

/-- **Obligation 2 of the checker**: if `fastestOK` passes, no feasible plan is faster than the
first point, on a table `dc` under which the bound it names holds. -/
theorem le_makespan_of_fastestOK (hp : 1 ≤ C.p) (hpt : C.p ≤ C.t)
    {dc : Fin C.n → Fin C.n → ℕ}
    (hD : C.schedAssumed = true → SchedDominated (C.network dc) C.t C.p)
    (hW : C.fastest = .work → C.triAssumed = true → WorkBounded (C.network dc) C.t C.p)
    (hPr : C.fastest.isPrice = true → C.triAssumed = true →
      (C.network dc).PriceBounded C.t C.p)
    (hfast : C.fastestOK C.bound = true) {P : Plan C.n C.t C.p}
    (hP : Feasible (C.network dc) P) : ∀ x ∈ C.front.head?, x.2 ≤ planMakespan P := by
  intro x hx
  have hno : ∀ g : Kind2, g.isPrice = false → g.isPrice = true → C.triAssumed = true →
      (C.network dc).PriceBounded C.t C.p :=
    fun g hf ht => absurd (hf ▸ ht) (by decide)
  rw [Option.mem_def] at hx
  simp only [fastestOK, hx] at hfast
  by_cases h0 : x.2 = 0
  · rw [h0]
    exact Nat.zero_le _
  simp only [h0, decide_false, Bool.false_or] at hfast
  cases hk : C.fastest with
  | closed =>
    rw [hk] at hfast
    simp only [Bool.and_eq_true, decide_eq_true_eq, symmetric] at hfast
    have hS : (C.network dc).dbar = (C.network dc).d := funext fun i => (hfast.1 i).symm
    rw [hfast.2]
    exact hP.minOf_le_makespan hS C.c hp hpt
  | relaxed =>
    rw [hk] at hfast
    simp only [decide_eq_true_eq] at hfast
    by_contra hlt
    push Not at hlt
    have := C.bound_le hp hpt hD .relaxed (hno _ rfl) hP hlt
    rw [hfast] at this
    exact absurd this (by simp)
  | roles =>
    rw [hk] at hfast
    simp only [decide_eq_true_eq] at hfast
    by_contra hlt
    push Not at hlt
    have := C.bound_le hp hpt hD .roles (hno _ rfl) hP hlt
    rw [hfast] at this
    exact absurd this (by simp)
  | balanced =>
    rw [hk] at hfast
    simp only [decide_eq_true_eq] at hfast
    by_contra hlt
    push Not at hlt
    have := C.bound_le hp hpt hD .balanced (hno _ rfl) hP hlt
    rw [hfast] at this
    exact absurd this (by simp)
  | search =>
    rw [hk] at hfast
    simp only [decide_eq_true_eq] at hfast
    by_contra hlt
    push Not at hlt
    have := C.bound_le hp hpt hD .search (hno _ rfl) hP hlt
    rw [hfast] at this
    exact absurd this (by simp)
  | work =>
    rw [hk] at hfast
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hfast
    rw [hfast.2]
    exact hW hk hfast.1 hP
  | price level q prices =>
    rw [hk] at hfast
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hfast
    obtain ⟨⟨htri, hlev⟩, hok⟩ := hfast
    have := lt_makespan_of_priceFastOK (N := C.network dc) (hPr (by simp [hk, Kind2.isPrice]) htri)
      hp hok hP
    omega
  | _ => rw [hk] at hfast; simp at hfast

/-- **The obligations imply the front, for any family of gap bounds.** The header, the monotone
points and the last cost are the checker's; the plans are feasible on `C.network dc` with their
points; `gapsOK` passes for bounds that are lower bounds on that network; and no feasible plan is
faster than the first point. `sound_of_obligations` is the case of the bounds of `Cert2.check`;
`CentralCert.checkPrice` (CheckerCentralPrice.lean) adds the kind `price-central`. -/
theorem front_of_bounds (hhead : C.headerOK = true)
    (hmono : strictlyMonotone C.front = true) (hlast : C.lastOK = true)
    (dc : Fin C.n → Fin C.n → ℕ)
    (hplans : C.plans.length = C.front.length ∧ ∀ x ∈ C.plans.zip C.front,
      Feasible (C.network dc) x.1 ∧ planCost C.c x.1 = x.2.1 ∧ planMakespan x.1 = x.2.2)
    (bound : Kind2 → ℕ → WithTop ℕ) (hgaps : gapsOK bound C.front C.gaps = true)
    (hbound : ∀ g ∈ C.gaps, ∀ {P : Plan C.n C.t C.p}, Feasible (C.network dc) P →
      ∀ M, planMakespan P < M → bound g M ≤ (planCost C.c P : WithTop ℕ))
    (hfast : ∀ {P : Plan C.n C.t C.p}, Feasible (C.network dc) P →
      ∀ x ∈ C.front.head?, x.2 ≤ planMakespan P) :
    IsParetoFront (achievable (C.network dc) C.c C.t C.p) C.front := by
  simp only [headerOK, Bool.and_eq_true, decide_eq_true_eq] at hhead
  obtain ⟨⟨⟨⟨-, -⟩, hpt⟩, -⟩, -⟩ := hhead
  refine ⟨fun x hx => ?_, fun y hy => ?_, ?_⟩
  · -- 1. Every point is achieved by its plan.
    obtain ⟨P, hPx⟩ := exists_mem_zip_of_mem hplans.1 hx
    obtain ⟨hok, hcost, hmk⟩ := hplans.2 _ hPx
    exact ⟨P, hok, Prod.ext hcost hmk⟩
  · -- 2–4. Every feasible plan is weakly dominated.
    obtain ⟨P, hP, rfl⟩ := hy
    refine exists_le_of_gapsOK bound _ C.front C.gaps
      (fun g hg M hM => hbound g hg hP M hM) hgaps (hfast hP) (fun x hx => ?_)
    simp only [lastOK] at hlast
    rw [Option.mem_def] at hx
    rw [hx] at hlast
    simp only [decide_eq_true_eq] at hlast
    rw [hlast]
    exact hP.minOf_le_cost_emin C.c hpt
  · -- The points are pairwise incomparable.
    refine (pairwise_of_strictlyMonotone hmono).imp fun {a b} hab => ⟨fun hle => ?_, fun hle => ?_⟩
    · exact absurd (Prod.le_def.mp hle).1 (not_le.mpr hab.2)
    · exact absurd (Prod.le_def.mp hle).2 (not_le.mpr hab.1)

/-- **The obligations of the v2 checker, with the plans' feasibility as a hypothesis.** The
header, the monotone points, the last cost and the bounds are the checker's; obligation 1 is
stated for the table `dc`: one plan per point, each feasible on `C.network dc` with the point's
cost and makespan. `check_sound_of_workBounded` gets it from the simulation of hub–central legs,
which holds for every table; a certificate that lists central flights gets it for the tables that
agree with them (`CentralCert.check_sound_of_workBounded`, CheckerCentral.lean). -/
theorem sound_of_obligations (hhead : C.headerOK = true)
    (hmono : strictlyMonotone C.front = true) (hlast : C.lastOK = true)
    (hbounds : C.boundsCheck = true) (dc : Fin C.n → Fin C.n → ℕ)
    (hplans : C.plans.length = C.front.length ∧ ∀ x ∈ C.plans.zip C.front,
      Feasible (C.network dc) x.1 ∧ planCost C.c x.1 = x.2.1 ∧ planMakespan x.1 = x.2.2)
    (hD : C.schedAssumed = true → SchedDominated (C.network dc) C.t C.p)
    (hW : C.fastest = .work → C.triAssumed = true → WorkBounded (C.network dc) C.t C.p)
    (hPr : C.usesPrice = true → C.triAssumed = true → (C.network dc).PriceBounded C.t C.p) :
    IsParetoFront (achievable (C.network dc) C.c C.t C.p) C.front := by
  rw [boundsCheck_eq, Bool.and_eq_true] at hbounds
  obtain ⟨hfast, hgaps⟩ := hbounds
  have hhead' := hhead
  simp only [headerOK, Bool.and_eq_true, decide_eq_true_eq] at hhead'
  obtain ⟨⟨⟨⟨-, hp⟩, hpt⟩, -⟩, -⟩ := hhead'
  refine C.front_of_bounds hhead hmono hlast dc hplans C.bound hgaps
    (fun g hg P hP M hM => C.bound_le hp hpt hD g (fun hpr => hPr (by
      simp only [usesPrice, Bool.or_eq_true, List.any_eq_true]
      exact .inr ⟨g, hg, hpr⟩)) hP hM)
    fun hP => C.le_makespan_of_fastestOK hp hpt hD hW
      (fun hf => hPr (by simp [usesPrice, hf])) hfast hP

/-- **Soundness of the v2 checker, in terms of what its bounds use of the central table.** If
`check` accepts a certificate, its points are exactly the Pareto front of every feasible plan,
for every table `dc` of central flight durations such that

* every feasible plan is dominated by a scheduled configuration (`SchedDominated`), if the
  certificate lists `A1-NS` or `T+AL`;
* the work bound holds (`WorkBounded`: every feasible plan has makespan at least `W`), if the
  `fastest` kind is `work` and the certificate lists `T` or `T+AL`;
* the price bound of the least table that (T) allows holds (`Network.PriceBounded`), if the
  certificate uses `price` and lists `T` or `T+AL`.

The `relaxed` bounds need no assumption, the `roles`, `lagrangian`, `balanced` and `search`
bounds schedulable domination, `fastest closed` (S), which the checker tests, `fastest work`
the work bound, and `price` the price bound of the least table. -/
theorem check_sound_of_workBounded (h : C.check = true) (dc : Fin C.n → Fin C.n → ℕ)
    (hD : C.schedAssumed = true → SchedDominated (C.network dc) C.t C.p)
    (hW : C.fastest = .work → C.triAssumed = true → WorkBounded (C.network dc) C.t C.p)
    (hPr : C.usesPrice = true → C.triAssumed = true → (C.network dc).PriceBounded C.t C.p) :
    IsParetoFront (achievable (C.network dc) C.c C.t C.p) C.front := by
  simp only [check, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hhead, hmono⟩, hplans⟩, hlast⟩, hbounds⟩ := h
  simp only [plansOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hplans
  exact C.sound_of_obligations hhead hmono hlast hbounds dc
    ⟨hplans.1, fun x hx => ⟨planOK_feasible dc (hplans.2 x hx).1.1, (hplans.2 x hx).1.2,
      (hplans.2 x hx).2⟩⟩ hD hW hPr

/-- **Soundness of the v2 checker under schedulable domination.** If `check` accepts a
certificate, its points are exactly the Pareto front of every feasible plan, for every table
`dc` of central flight durations under which every feasible plan is dominated by a scheduled
configuration (`SchedDominated`) if the certificate lists `A1-NS` or `T+AL`, and which satisfies
the hub triangles (T) if the certificate lists `T`; so for **every** table if it lists none of
the three. The `relaxed` bounds need no assumption, the `roles`, `lagrangian`, `balanced` and
`search` bounds schedulable domination, and `fastest closed` (S), which the checker tests.
`fastest work` needs the work bound of Proposition 3.7, which holds under (T), and under
schedulable domination (`SchedDominated.workBounded`); `price` needs the price bound of the least
table, which holds under (T), and under schedulable domination (`SchedDominated.priceBounded`):
so a certificate that lists `T+AL` and not `T` needs no hypothesis for them. Theorem 5.3 gives schedulable domination under (A1-NS)
(`check_sound_A1NS`), and Theorem 5.12 under the hub triangles (T) for the aligned durations of
a certificate that lists `T+AL` (`check_sound_aligned`, CheckerAligned.lean). -/
theorem check_sound_of_schedDominated (h : C.check = true) (dc : Fin C.n → Fin C.n → ℕ)
    (hD : C.schedAssumed = true → SchedDominated (C.network dc) C.t C.p)
    (hT : C.assumptions.contains "T" = true → (C.network dc).ATriHub2) :
    IsParetoFront (achievable (C.network dc) C.c C.t C.p) C.front := by
  -- `T` or `T+AL` is listed: (T) holds, or schedulable domination.
  have hroute : C.triAssumed = true →
      (C.network dc).ATriHub2 ∨ SchedDominated (C.network dc) C.t C.p := fun htri => by
    by_cases hlist : C.assumptions.contains "T" = true
    · exact .inl (hT hlist)
    · have hAL : C.assumptions.contains "T+AL" = true := by
        rw [triAssumed, Bool.or_eq_true] at htri
        exact htri.resolve_left hlist
      exact .inr (hD (by rw [schedAssumed, hAL, Bool.or_true]))
  refine C.check_sound_of_workBounded h dc hD (fun _ htri => ?_) fun _ htri => ?_
  · rcases hroute htri with h' | h'
    · exact h'.workBounded
    · exact h'.workBounded
  · rcases hroute htri with h' | h'
    · exact h'.priceBounded
    · exact h'.priceBounded

/-- **Soundness under (A1-NS)**, whatever the certificate lists: Theorem 5.3 gives schedulable
domination, under which the work bound and the price bound of the least table hold as well. -/
theorem check_sound_A1NS (h : C.check = true) (dc : Fin C.n → Fin C.n → ℕ)
    (hA : (C.network dc).A1NS) : IsParetoFront (achievable (C.network dc) C.c C.t C.p) C.front :=
  C.check_sound_of_workBounded h dc (fun _ => schedDominated_of_A1NS hA (C.le_of_check h))
    (fun _ _ => (schedDominated_of_A1NS hA (C.le_of_check h)).workBounded)
    fun _ _ => (schedDominated_of_A1NS hA (C.le_of_check h)).priceBounded

/-- A certificate that does not list `T+AL` gets the bounds on scheduled configurations only if
it lists `A1-NS`. -/
theorem contains_of_schedAssumed (hno : C.assumptions.contains "T+AL" = false)
    (hs : C.schedAssumed = true) : C.assumptions.contains "A1-NS" = true := by
  rw [schedAssumed, hno, Bool.or_false] at hs
  exact hs

/-- **Soundness of the v2 checker, for a certificate that does not list `T+AL`.** If `check`
accepts such a certificate, its points are exactly the Pareto front of every feasible plan, for
every table `dc` of central flight durations that satisfies (A1-NS) if the certificate lists
`A1-NS` and the hub triangles (T) if it lists `T`; so for **every** table if it lists neither.
The `relaxed` bounds need no assumption, the `roles`, `lagrangian`, `balanced` and `search`
bounds (A1-NS), `fastest closed` (S), which the checker tests, and `fastest work` (T) (or
(A1-NS), `check_sound_A1NS`). For a certificate that lists `T+AL`: `check_sound_aligned`
(CheckerAligned.lean). -/
theorem check_sound (h : C.check = true) (hno : C.assumptions.contains "T+AL" = false)
    (dc : Fin C.n → Fin C.n → ℕ)
    (hA : C.assumptions.contains "A1-NS" = true → (C.network dc).A1NS)
    (hT : C.assumptions.contains "T" = true → (C.network dc).ATriHub2) :
    IsParetoFront (achievable (C.network dc) C.c C.t C.p) C.front :=
  C.check_sound_of_schedDominated h dc (fun hs =>
    schedDominated_of_A1NS (hA (C.contains_of_schedAssumed hno hs)) (C.le_of_check h)) hT

/-- **Soundness without assumption**, when the certificate lists none of `A1-NS`, `T+AL` and
`T`. -/
theorem check_sound_of_not_A1NS (h : C.check = true)
    (hno : C.assumptions.contains "A1-NS" = false)
    (hnoT : C.assumptions.contains "T+AL" = false)
    (hnoW : C.assumptions.contains "T" = false) (dc : Fin C.n → Fin C.n → ℕ) :
    IsParetoFront (achievable (C.network dc) C.c C.t C.p) C.front :=
  C.check_sound h hnoT dc (fun h' => absurd (hno ▸ h') (by decide))
    fun h' => absurd (hnoW ▸ h') (by decide)

/-- **Soundness, minimal-elements form**, for a certificate that does not list `T+AL`. -/
theorem check_sound_minimal (h : C.check = true) (hno : C.assumptions.contains "T+AL" = false)
    (dc : Fin C.n → Fin C.n → ℕ)
    (hA : C.assumptions.contains "A1-NS" = true → (C.network dc).A1NS)
    (hT : C.assumptions.contains "T" = true → (C.network dc).ATriHub2) (x : ℕ × ℕ) :
    x ∈ C.front ↔ Minimal (· ∈ achievable (C.network dc) C.c C.t C.p) x :=
  (C.check_sound h hno dc hA hT).mem_iff_minimal x

/-- **Soundness of the v2 checker for the certificates that rest on the work and price bounds
alone.** If `check` accepts a certificate that lists neither `A1-NS` nor `T+AL`, its points are
exactly the Pareto front of every feasible plan, for every table `dc` of central flight durations
that satisfies the hub triangles through `C_I` or through `C_G`, and (T) if the certificate uses
`price`; in particular for every table that satisfies (T), the assumption `T` states. Without
`A1-NS` or `T+AL` the kinds `roles`, `lagrangian`, `balanced` and `search` give the bound `0`, so
the only bounds that use the central table are `fastest work`, through the work bound of
Proposition 3.7, and `price`, through the price bound of Proposition 3.8 verified on the least
table that (T) allows. -/
theorem check_sound_work (h : C.check = true) (hA : C.assumptions.contains "A1-NS" = false)
    (hAL : C.assumptions.contains "T+AL" = false) (dc : Fin C.n → Fin C.n → ℕ)
    (hT : (C.network dc).ATriHub ∨ (C.network dc).ATriHubGoal)
    (hPr : C.usesPrice = true → (C.network dc).ATriHub2) :
    IsParetoFront (achievable (C.network dc) C.c C.t C.p) C.front :=
  C.check_sound_of_workBounded h dc
    (fun hs => absurd hs (by rw [schedAssumed, hA, hAL]; decide))
    (fun _ _ => workBounded_of_hub hT) fun hu _ => (hPr hu).priceBounded

/-- **Theorem 8.9(b) under (T)**, the assumption `T` states: (T) contains the hub triangles
through `C_I`. -/
theorem check_sound_work_hub2 (h : C.check = true) (hA : C.assumptions.contains "A1-NS" = false)
    (hAL : C.assumptions.contains "T+AL" = false) (dc : Fin C.n → Fin C.n → ℕ)
    (hT : (C.network dc).ATriHub2) :
    IsParetoFront (achievable (C.network dc) C.c C.t C.p) C.front :=
  C.check_sound_work h hA hAL dc (.inl hT.1) fun _ => hT

end Cert2

end ZenoFront
