/-
Copyright (c) 2026 Hother. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ZenoFront.Payment
public import ZenoFront.PairSched
public import ZenoFront.NSFront
public import ZenoFront.Counterexamples

/-!
# Theorem 5.3 for aligned instances

**Theorem 5.12 (schedulable domination, aligned instances)**, Theorem A of
`doc/theory/aligned-conjecture.md`. Assume the hub triangles (T) (`Network.ATriHub2`, which (AΔ)
implies), an aligned instance (`Network.Aligned`: no pair of cities is crossed) and `p ≤ t`.
Every feasible plan gives a valid scheduled configuration `S` with `2t − p` landings, closed
form (Lemma 5.5) at most the plan's makespan, and landings that are a sub-multiset of the
central landings of the plan (`schedulableDomination_aligned`). This is Theorem 5.3 with
"(T) and aligned" in place of (A1-NS): the central table may be directed, may violate the
triangle inequality between three central cities and may have flights longer than both hub
detours.

The proof follows the working paper:

* **Step 1** (`Feasible.exists_legSys`, `LegSys.OK.exists_normal`): the plan is a leg system
  (Lemma 1.2), and has a normal one on the same legs (Lemma 1.4).
* **Step 2** (`Repair.lean`, `Payment.lean`): the starts and the ends of its segments are paired
  again (Lemma 4.1, where alignment chooses (R) or (F) on every full path); every pair is flown
  through a city or idle, the pairs with a city are paid by distinct legs of the plan that land
  there (Lemma 5.1), and every passenger has a crossing or a link.
* **Steps 3–5** (`PairSys.OK.exists_sched`, `PairSched.lean`): the pairs give the configuration.

Here the pairs of a normal leg system are assembled into a `PairSys` on the starts of its
segments (`LegSys.OK.exists_sched`), and the corollaries of Theorem 5.3 are instantiated
(`SchedDominated`, NSFront.lean): the template plan, Corollary 5.4, Corollary 5.6 and
Corollary 5.11 hold under (T) for an aligned instance. With a crossed pair the statement can
fail: the instance of Example 5.10 satisfies (AΔ), is not aligned (`Shuttle.net_not_aligned`),
and has a feasible plan that no scheduled configuration dominates
(`Shuttle.not_schedDominated`).

## Main results

* `ZenoFront.LegSys.OK.exists_sched`: a normal leg system gives the scheduled configuration.
* `ZenoFront.schedulableDomination_aligned`: **Theorem 5.12**.
* `ZenoFront.schedDominated_of_aligned`: it gives `SchedDominated`.
* `ZenoFront.schedulableDomination_template_aligned`,
  `ZenoFront.Feasible.exists_roleConfig_aligned`,
  `ZenoFront.minimal_achievable_iff_schedPoints_aligned`,
  `ZenoFront.isParetoFront_achievable_iff_schedPoints_aligned`,
  `ZenoFront.minimal_achievable_iff_configPoints_aligned`,
  `ZenoFront.schedulableDomination_family_aligned`: the aligned forms of Theorem 5.3 with its
  template, of Corollaries 5.4 and 5.6 and of Corollary 5.11.
* `ZenoFront.minimal_achievable_congr_aligned`: the front of an aligned instance does not depend
  on its central table, among those that satisfy (T).
* `ZenoFront.Shuttle.net_not_aligned`, `ZenoFront.Shuttle.lt_tmpl`,
  `ZenoFront.Shuttle.not_schedDominated`: the instance of Example 5.10 is not aligned, and the
  conclusion of Theorem 5.12 fails on it.
-/

@[expose] public section

namespace ZenoFront

open Finset

variable {n t p : ℕ}

/-- A sum over the values of a partial map that takes each value at most once is at most the
sum over all values. -/
theorem sum_elim_le_sum {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]
    (f : κ → Option ι) (hf : ∀ a b i, f a = some i → f b = some i → a = b) (g : ι → ℕ) :
    ∑ a, (f a).elim 0 g ≤ ∑ i, g i := by
  calc ∑ a, (f a).elim 0 g = ∑ a, ∑ i, (if f a = some i then g i else 0) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        cases hfa : f a with
        | none => simp
        | some j => simp [Finset.sum_ite_eq]
    _ = ∑ i, ∑ a, (if f a = some i then g i else 0) := Finset.sum_comm
    _ ≤ ∑ i, g i := by
        refine Finset.sum_le_sum fun i _ => ?_
        by_cases hex : ∃ a, f a = some i
        · obtain ⟨a₀, ha₀⟩ := hex
          rw [Finset.sum_eq_single a₀ (fun b _ hb => by
            rw [ite_eq_right fun hfb => hb (hf b a₀ i hfb ha₀)]) (fun hn =>
              absurd (Finset.mem_univ a₀) hn), ite_eq_left ha₀]
        · rw [Finset.sum_eq_zero fun a _ => ite_eq_right fun hfa => hex ⟨a, hfa⟩]
          exact Nat.zero_le _

theorem landCost_eq_landCity (c : Fin n → ℕ) (ℓ : Leg n t) :
    landCost c ℓ = ℓ.landCity.elim 0 c := by
  unfold landCost Leg.landCity
  rcases ℓ.dst with _ | x | _ <;> rfl

namespace LegSys

variable {ι : Type} [Fintype ι] [DecidableEq ι] {L : LegSys n t p ι} {N : Network n}

/-- **Steps 2–5 of the aligned proof**, on a normal leg system. Assume (T), an aligned instance,
`1 ≤ p ≤ t` and a bound `M` on the arrivals. Some valid scheduled configuration has `2t − p`
landings and closed form at most `M`, and costs at most the landings of the legs for every cost
function: its landings are paid by distinct legs that land in the same cities. -/
theorem OK.exists_sched (h : L.OK N) (hN : L.Normal) (hT : N.ATriHub2) (hAl : N.Aligned) {M : ℕ}
    (hM : ∀ i, (L.leg i).arr ≤ M) (hp : 0 < p) (hpt : p ≤ t) :
    ∃ S : Sched n p, S.Valid ∧ S.size = 2 * t - p ∧
      (∀ c : Fin n → ℕ, S.cost c ≤ ∑ i, landCost c (L.leg i)) ∧ S.tmpl N.d N.dbar ≤ M := by
  classical
  -- The pairs, by their starts.
  have hme : ∀ a : {s // L.IsStart s}, ∃ e, h.mate a.1 = some e := fun a => h.exists_mate a.2
  choose me hme using hme
  have hme_end : ∀ a, L.IsEnd (me a) := fun a => (h.mate_isStart (hme a)).2
  have hme_inj : Function.Injective me := fun a b hab =>
    Subtype.ext (h.mate.inj (hme a) (hab ▸ hme b))
  let nx : {s // L.IsStart s} ≃. {s // L.IsStart s} :=
    pequivOfRel (fun a b => L.succ (me a) = some b.1)
      (fun _ _ _ h₁ h₂ => Subtype.ext (Option.some.inj (h₁.symm.trans h₂)))
      (fun _ _ _ h₁ h₂ => hme_inj (L.succ.inj h₁ h₂))
  have hnx : ∀ a b, nx a = some b ↔ L.succ (me a) = some b.1 := fun a b =>
    pequivOfRel_eq_some
  let Q : PairSys n t p {s // L.IsStart s} :=
    { sI := fun a => (L.leg a.1).src.isCI
      eI := fun a => (L.leg (me a)).dst.isCI
      dep := fun a => (L.leg a.1).dep
      arr := fun a => (L.leg (me a)).arr
      city := fun a => (h.role a.1).pay.bind fun ℓ => (L.leg ℓ).landCity
      nxt := nx
      start := fun k => ⟨L.start k, by simp [IsStart, h.start_ci k]⟩
      ea := fun a => (h.role a.1).ea
      xb := fun a => (h.role a.1).xb }
  have hnxt : ∀ a b, Q.nxt a = some b ↔ L.succ (me a) = some b.1 := hnx
  have hcity : ∀ a x, Q.city a = some x → ∃ ℓ, (h.role a.1).pay = some ℓ ∧
      (L.leg ℓ).dst = .city x := fun a x hx => by
    obtain ⟨ℓ, hℓ, hx'⟩ := Option.bind_eq_some_iff.mp hx
    exact ⟨ℓ, hℓ, Leg.landCity_eq_some.mp hx'⟩
  have hOK : Q.OK N M := by
    refine ⟨fun a b hab => ?_, fun a b hab => ?_, fun a ha => ?_, fun b => ?_, fun k k' hk => ?_,
      fun k => ?_, fun a x hx => ?_, fun a ha => ?_, fun a => hM _, fun π => ?_⟩
    · exact congrArg Loc.isCI (h.succ_ok _ _ ((hnxt a b).mp hab)).1.symm
    · exact (h.succ_ok _ _ ((hnxt a b).mp hab)).2
    · -- A pair without next pair ends with a leg without successor.
      have hnone : L.succ (me a) = none := by
        cases hs : L.succ (me a) with
        | none => rfl
        | some j =>
          have hj : L.IsStart j := by
            unfold IsStart
            rw [← (h.succ_ok _ _ hs).1]
            exact hme_end a
          have : Q.nxt a = some ⟨j, hj⟩ := (hnxt a ⟨j, hj⟩).mpr hs
          rw [ha] at this
          cases this
      show (L.leg (me a)).dst.isCI = false
      rw [h.sink _ hnone]
      rfl
    · -- The pairs without predecessor start with the first legs of the planes.
      constructor
      · intro hb
        have hnone : L.succ.symm b.1 = none := by
          cases hs : L.succ.symm b.1 with
          | none => rfl
          | some i =>
            have hi := L.succ.eq_some_iff.mp hs
            have hiend : L.IsEnd i := by
              unfold IsEnd
              rw [(h.succ_ok _ _ hi).1]
              exact b.2
            obtain ⟨s, hs'⟩ := h.exists_mate_symm hiend
            have hsI := (h.mate_isStart hs').1
            have hmes : me ⟨s, hsI⟩ = i := Option.some.inj ((hme ⟨s, hsI⟩).symm.trans hs')
            have : Q.nxt ⟨s, hsI⟩ = some b := (hnxt _ b).mpr (by rw [hmes]; exact hi)
            rw [← Q.nxt.eq_some_iff, hb] at this
            cases this
        obtain ⟨k, hk⟩ := (h.source b.1).mp hnone
        exact ⟨k, Subtype.ext hk⟩
      · rintro ⟨k, rfl⟩
        rw [Option.eq_none_iff_forall_ne_some]
        intro a ha
        have := (hnxt a _).mp (Q.nxt.eq_some_iff.mp ha)
        have hsrc := (h.source (L.start k)).mpr ⟨k, rfl⟩
        rw [← L.succ.eq_some_iff, hsrc] at this
        cases this
    · exact h.start_inj (congrArg Subtype.val hk)
    · show (L.leg (L.start k)).src.isCI = true
      rw [h.start_ci k]
      rfl
    · -- A pair with a city can be flown through it (Lemma 4.1).
      obtain ⟨ℓ, hℓ, hx'⟩ := hcity a x hx
      obtain ⟨y, hy, hb⟩ := h.pair_flown hT hAl hN a.2 (hme a) hℓ
      obtain rfl : y = x := Loc.city.inj (hy.symm.trans hx')
      exact hb
    · -- A pair without city is idle.
      have hpay : (h.role a.1).pay = none := by
        cases hpa : (h.role a.1).pay with
        | none => rfl
        | some ℓ =>
          obtain ⟨y, hy, -⟩ := h.pair_flown hT hAl hN a.2 (hme a) hpa
          have hc : Q.city a = some y := by
            show (h.role a.1).pay.bind _ = some y
            rw [hpa]
            exact Leg.landCity_eq_some.mpr hy
          rw [ha] at hc
          cases hc
      obtain ⟨h₁, h₂⟩ := h.pair_idle hT (hme a) hpay
      exact ⟨congrArg Loc.isCI h₁, h₂⟩
    · -- Every passenger has a crossing or a link.
      obtain ⟨a, b, ea, eb, ℓa, ℓb, x, hsa, hsb, hma, hmb, hea, hxb, hpa, hpb, hxa, hxb', hci,
        hcg, hlink⟩ := h.exists_pax_pair hT hAl hN π
      have hmea : me ⟨a, hsa⟩ = ea := Option.some.inj ((hme ⟨a, hsa⟩).symm.trans hma)
      have hmeb : me ⟨b, hsb⟩ = eb := Option.some.inj ((hme ⟨b, hsb⟩).symm.trans hmb)
      refine ⟨⟨a, hsa⟩, ⟨b, hsb⟩, x, hea, hxb, ?_, ?_, ?_, ?_, fun hne => ?_⟩
      · show (h.role a).pay.bind _ = some x
        rw [hpa]
        exact Leg.landCity_eq_some.mpr hxa
      · show (h.role b).pay.bind _ = some x
        rw [hpb]
        exact Leg.landCity_eq_some.mpr hxb'
      · show (L.leg a).src.isCI = true
        rw [hci]
        rfl
      · show (L.leg (me ⟨b, hsb⟩)).dst.isCI = false
        rw [hmeb, hcg]
        rfl
      · obtain ⟨h₁, h₂, h₃⟩ := hlink fun hab => hne (Subtype.ext hab)
        refine ⟨?_, ?_, ?_⟩
        · show (L.leg (me ⟨a, hsa⟩)).dst.isCI = true
          rw [hmea, h₁]
          rfl
        · show (L.leg b).src.isCI = false
          rw [h₂]
          rfl
        · show (L.leg a).dep + N.d x + N.dbar x ≤ (L.leg (me ⟨b, hsb⟩)).arr
          rw [hmeb]
          exact h₃
  obtain ⟨S, hS, hsize, hcost, htmpl⟩ := hOK.exists_sched hp hpt
  refine ⟨S, hS, hsize, fun c => (hcost c).trans ?_, htmpl⟩
  -- Lemma 5.1: the cities of the pairs are paid by distinct legs.
  have hterm : ∀ a : {s // L.IsStart s}, (Q.city a).elim 0 c =
      ((h.role a.1).pay).elim 0 fun ℓ => landCost c (L.leg ℓ) := fun a => by
    show ((h.role a.1).pay.bind fun ℓ => (L.leg ℓ).landCity).elim 0 c = _
    cases (h.role a.1).pay with
    | none => rfl
    | some ℓ => exact (landCost_eq_landCity c (L.leg ℓ)).symm
  rw [Finset.sum_congr rfl fun a _ => hterm a]
  exact sum_elim_le_sum (fun a : {s // L.IsStart s} => (h.role a.1).pay)
    (fun a b ℓ ha hb => Subtype.ext (h.pay_inj hT hN a.2 b.2 ha hb)) _

end LegSys

/-- A feasible plan with a passenger has a plane. -/
theorem Feasible.pos_of_pos {N : Network n} {P : Plan n t p} (hP : Feasible N P) (ht : 0 < t) :
    0 < p := by
  by_contra hp0
  obtain rfl : p = 0 := by omega
  obtain ⟨route, hperm, -, hfin⟩ := hP.pax ⟨0, ht⟩
  have hnil : paxLegs P ⟨0, ht⟩ = [] := by simp [paxLegs, allLegs]
  rw [hnil] at hperm
  rw [hperm.eq_nil] at hfin
  cases hfin

/-- **Theorem 5.12 (schedulable domination, aligned instances).** Assume the hub triangles (T),
which (AΔ) implies, an aligned instance and `p ≤ t`. Every feasible plan gives a valid scheduled
configuration with `2t − p` landings, closed form at most the plan's makespan, and landings (the
cities of its drop-offs, pick-ups and crossings) that are a sub-multiset of the central landings
of the plan: every city is used at most as often as the plan lands there. Hence its cost is at
most the plan's for every cost function `c`, with the same configuration. No event order and no
hypothesis on zero durations or on the central table beyond (T) is needed. -/
theorem schedulableDomination_aligned {N : Network n} (hpt : p ≤ t) (hT : N.ATriHub2)
    (hAl : N.Aligned) {P : Plan n t p} (hP : Feasible N P) :
    ∃ S : Sched n p, S.Valid ∧ S.size = 2 * t - p ∧ S.landings ≤ planLandings P ∧
      (∀ c : Fin n → ℕ, S.cost c ≤ planCost c P) ∧ S.tmpl N.d N.dbar ≤ planMakespan P := by
  rcases Nat.eq_zero_or_pos t with ht | ht
  · subst ht
    obtain rfl : p = 0 := by omega
    obtain ⟨h₁, h₂, -, h₄⟩ := Sched.empty_spec (n := n) (fun _ => 0) N.d N.dbar
    exact ⟨Sched.empty, h₁, h₂, by simp [Sched.landings],
      fun c => by rw [(Sched.empty_spec c N.d N.dbar).2.2.1]; exact Nat.zero_le _, by omega⟩
  have hp : 0 < p := hP.pos_of_pos ht
  -- Step 1: a normal leg system on the legs of the plan.
  obtain ⟨L, hOK, hleg⟩ := hP.exists_legSys
  obtain ⟨L', hOK', hNorm, hleg', -, -⟩ := hOK.exists_normal
  have hL : L'.leg = planLeg P := hleg'.trans hleg
  have hM : ∀ a, (L'.leg a).arr ≤ planMakespan P := fun a => by
    rw [hL]
    exact (arr_le_endTime (P a.1) .ci 0 (hP.planes a.1).route
      (fun m hm => ((hP.planes a.1).flies m hm).dep_le_arr) _ (planLeg_mem a)).trans
      (endTime_le_planMakespan P a.1)
  -- Steps 2–5.
  obtain ⟨S, hS, hsize, hcost, htmpl⟩ := hOK'.exists_sched hNorm hT hAl hM hp hpt
  have hcost' : ∀ c : Fin n → ℕ, S.cost c ≤ planCost c P := fun c => by
    have := hcost c
    rwa [hL, sum_landCost_planLeg] at this
  exact ⟨S, hS, hsize, le_planLandings_iff_forall_cost_le.mpr fun c => by
    rw [← S.cost_eq_cost_landings]
    exact hcost' c, hcost', htmpl⟩

/-! ### The corollaries of Theorem 5.3, for aligned instances -/

/-- Schedulable domination holds under (T) for an aligned instance, with `p ≤ t`. -/
theorem schedDominated_of_aligned {N : Network n} (hT : N.ATriHub2) (hAl : N.Aligned)
    (hpt : p ≤ t) : SchedDominated N t p :=
  fun _ hP => schedulableDomination_aligned hpt hT hAl hP

/-- **Theorem 5.12, with the template plan.** Under (T), for an aligned instance and `p ≤ t`,
every feasible plan is weakly dominated by a feasible plan without central flights: the template
of a valid scheduled configuration with `2t − p` landings, taken among the central landings of
the plan, which has exactly the landings of the configuration and makespan at most the
plan's. -/
theorem schedulableDomination_template_aligned {N : Network n} (hT : N.ATriHub2)
    (hAl : N.Aligned) (hpt : p ≤ t) {P : Plan n t p} (hP : Feasible N P) :
    ∃ S : Sched n p, S.Valid ∧ S.size = 2 * t - p ∧ S.landings ≤ planLandings P ∧
      (∀ c : Fin n → ℕ, S.cost c ≤ planCost c P) ∧
      Feasible N (S.tmplPlan (t := t) N.d N.dbar) ∧
      planLandings (S.tmplPlan (t := t) N.d N.dbar) = S.landings ∧
      (∀ c : Fin n → ℕ, planCost c (S.tmplPlan (t := t) N.d N.dbar) = S.cost c) ∧
      planMakespan (S.tmplPlan (t := t) N.d N.dbar) ≤ planMakespan P :=
  (schedDominated_of_aligned hT hAl hpt).template hP

/-- **Corollary 5.4 for aligned instances.** Under (T), for an aligned instance and `p ≤ t`,
every feasible plan gives a role configuration on the `p` planes with `2t − p` landings, taken
among the central landings of the plan, and every role load at most the makespan. -/
theorem Feasible.exists_roleConfig_aligned {N : Network n} (hT : N.ATriHub2) (hAl : N.Aligned)
    {P : Plan n t p} (hP : Feasible N P) (hpt : p ≤ t) :
    ∃ cfg : RoleConfig n p, size cfg.groups = 2 * t - p ∧
      landings cfg.groups ≤ planLandings P ∧
      (∀ c : Fin n → ℕ, totalCost c cfg.groups ≤ planCost c P) ∧
      ∀ k, cfg.roleLoad N k ≤ planMakespan P :=
  (schedDominated_of_aligned hT hAl hpt).exists_roleConfig hP

/-- **Corollary 5.6 for aligned instances.** Under (T), for an aligned instance and `p ≤ t`, the
minimal (cost, makespan) points of the feasible plans are the minimal points
`(c(S), M_tmpl(S))` of the valid scheduled configurations with `2t − p` landings. These depend on
the hub durations and the costs only, so the front does not depend on the central table. -/
theorem minimal_achievable_iff_schedPoints_aligned {N : Network n} (hT : N.ATriHub2)
    (hAl : N.Aligned) (c : Fin n → ℕ) (hpt : p ≤ t) (x : ℕ × ℕ) :
    Minimal (· ∈ achievable N c t p) x ↔ Minimal (· ∈ schedPoints N c t p) x :=
  (schedDominated_of_aligned hT hAl hpt).minimal_achievable_iff_schedPoints c x

/-- **Corollary 5.6 for aligned instances, Pareto-front form.** Under (T), for an aligned
instance and `p ≤ t`, a list of points is the Pareto front of the feasible plans iff it is the
Pareto front of `schedPoints`. -/
theorem isParetoFront_achievable_iff_schedPoints_aligned {N : Network n} (hT : N.ATriHub2)
    (hAl : N.Aligned) (c : Fin n → ℕ) (hpt : p ≤ t) (F : List (ℕ × ℕ)) :
    IsParetoFront (achievable N c t p) F ↔ IsParetoFront (schedPoints N c t p) F :=
  (schedDominated_of_aligned hT hAl hpt).isParetoFront_achievable_iff_schedPoints c F

/-- **Corollary 5.6 for aligned instances, as in the note.** Under (T), for an aligned instance
and `p ≤ t`, the front of the feasible plans is `Min 𝒦`, with `𝒦` the points
`(c(cfg), m(cfg))` of the role configurations on the `p` planes with passenger count `t`. -/
theorem minimal_achievable_iff_configPoints_aligned {N : Network n} (hT : N.ATriHub2)
    (hAl : N.Aligned) (c : Fin n → ℕ) (hpt : p ≤ t) (x : ℕ × ℕ) :
    Minimal (· ∈ achievable N c t p) x ↔ Minimal (· ∈ configPoints N c t p) x :=
  (schedDominated_of_aligned hT hAl hpt).minimal_achievable_iff_configPoints c x

/-- **The front of an aligned instance does not depend on its central table.** Two networks with
the same hub durations, both satisfying (T), one of them aligned (then so is the other), have
the same minimal (cost, makespan) points, for `p ≤ t`: both fronts are that of the scheduled
configurations, which read the hub durations only. In particular central flights as long as one
likes, which satisfy (T), give the same front: central flights do not help. -/
theorem minimal_achievable_congr_aligned {N N' : Network n} (hd : N'.d = N.d)
    (hdb : N'.dbar = N.dbar) (hT : N.ATriHub2) (hT' : N'.ATriHub2) (hAl : N.Aligned)
    (c : Fin n → ℕ) (hpt : p ≤ t) (x : ℕ × ℕ) :
    Minimal (· ∈ achievable N c t p) x ↔ Minimal (· ∈ achievable N' c t p) x := by
  have hAl' : N'.Aligned := fun a b => by
    rw [hd, hdb]
    exact hAl a b
  have hS : schedPoints N' c t p = schedPoints N c t p := by
    unfold schedPoints
    rw [hd, hdb]
  rw [minimal_achievable_iff_schedPoints_aligned hT hAl c hpt,
    minimal_achievable_iff_schedPoints_aligned hT' hAl' c hpt, hS]

/-- **Corollary 5.11 for aligned instances.** Under (T), for an aligned instance and `p ≤ t`,
every feasible plan gives ONE valid scheduled configuration `S` with `2t − p` landings and
`M_tmpl(S)` at most the plan's makespan that costs at most the plan for every cost function,
uses every city at most as often as the plan lands there, and bounds every max-type objective;
its template is a feasible plan with the landings of `S` and makespan `M_tmpl(S)`. -/
theorem schedulableDomination_family_aligned {N : Network n} (hT : N.ATriHub2)
    (hAl : N.Aligned) (hpt : p ≤ t) {P : Plan n t p} (hP : Feasible N P) :
    ∃ S : Sched n p, S.Valid ∧ S.size = 2 * t - p ∧ S.tmpl N.d N.dbar ≤ planMakespan P ∧
      (∀ c : Fin n → ℕ, S.cost c ≤ planCost c P) ∧
      (∀ i : Fin n, S.landings.count i ≤ (planLandings P).count i) ∧
      (∀ i ∈ S.landings, i ∈ planLandings P) ∧
      (∀ w : Fin n → ℕ, (S.landings.map w).sup ≤ ((planLandings P).map w).sup) ∧
      Feasible N (S.tmplPlan (t := t) N.d N.dbar) ∧
      planLandings (S.tmplPlan (t := t) N.d N.dbar) = S.landings ∧
      planMakespan (S.tmplPlan (t := t) N.d N.dbar) = S.tmpl N.d N.dbar :=
  (schedDominated_of_aligned hT hAl hpt).family hP

/-! ### A control: Example 5.10 is not aligned -/

/-- The instance of Example 5.10 (`d = (1, 3)`, `d̄ = (3, 1)`, a central flight of 2), which
satisfies (AΔ) (`Shuttle.net_ATri`), is not aligned: its two cities are crossed. Its front is not
that of the instance without the central flight (Example 5.10), so alignment cannot be dropped
from Theorem 5.12. -/
theorem Shuttle.net_not_aligned : ¬ Shuttle.net.Aligned := by
  intro h
  have := h 0 1
  simp [Shuttle.net, Shuttle.d, Shuttle.db] at this

/-- On the hub durations of Example 5.10, `d = (1, 3)` and `d̄ = (3, 1)`, every valid scheduled
configuration on 2 planes with 4 landings has closed form more than 8. If its role loads were at
most 8, each plane would have one crossing, which weighs 4 in either city, and the configuration
one drop-off and one pick-up at one city, which weigh 2 and 6 in some order: the plane with the
heavier one has role load at least 10. -/
theorem Shuttle.lt_tmpl (S : Sched 2 2) (hv : S.Valid) (hsize : S.size = 4) :
    8 < S.tmpl Shuttle.d Shuttle.db := by
  by_contra hle
  have htmpl : S.tmpl Shuttle.d Shuttle.db ≤ 8 := not_lt.mp hle
  have hload : ∀ k, S.load Shuttle.d Shuttle.db k ≤ 8 :=
    fun k => (S.load_le_tmpl _ _ k).trans htmpl
  have hd : ∀ i : Fin 2, 1 ≤ Shuttle.d i ∧ 1 ≤ Shuttle.db i ∧
      Shuttle.d i + Shuttle.db i = 4 := by decide
  have hlen : ∀ f : Fin 2 → ℕ, (∀ i, 1 ≤ f i) → ∀ l : List (Fin 2),
      l.length ≤ (l.map f).sum := by
    intro f hf l
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      have := hf a
      omega
  have hmem : ∀ (f : Fin 2 → ℕ) (l : List (Fin 2)) (a : Fin 2), a ∈ l → f a ≤ (l.map f).sum :=
    fun f l a ha => List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem ha)
  have hcross : ∀ k, load Shuttle.d (S.cross k) + load Shuttle.db (S.cross k) =
      4 * (S.cross k).card := fun k => by
    rw [← load_add_fun]
    have : (fun i => Shuttle.d i + Shuttle.db i) = fun _ => 4 := funext fun i => (hd i).2.2
    rw [this]
    simp [load, Multiset.map_const', Multiset.sum_replicate, mul_comm]
  -- Every plane has exactly one crossing.
  have hC : ∀ k, (S.cross k).card = 1 := fun k => by
    have h₁ := hlen Shuttle.d (fun i => (hd i).1) (S.drops k)
    have h₂ := hlen Shuttle.db (fun i => (hd i).2.1) (S.picks k)
    have h₃ := hload k
    have h₄ := hcross k
    obtain ⟨m, hm⟩ := hv.odd k
    unfold Sched.load at h₃
    omega
  -- So there is one drop-off and one pick-up.
  have hcnt : (S.drops 0).length + (S.drops 1).length =
      (S.picks 0).length + (S.picks 1).length := by
    simpa [Fin.sum_univ_two] using hv.count
  have hsz : (S.drops 0).length + (S.picks 0).length + (S.drops 1).length +
      (S.picks 1).length = 2 := by
    have := hsize
    simp only [Sched.size, Fin.sum_univ_two, hC] at this
    omega
  obtain ⟨v, hv1⟩ : ∃ v, 0 < (S.picks v).length := by
    by_contra hne
    push Not at hne
    have h0 := hne 0
    have h1 := hne 1
    omega
  have hcity := hv.city v 0 hv1
  rw [List.getElem?_eq_getElem hv1] at hcity
  obtain ⟨y, hy⟩ : ∃ y, (S.picks v)[0] = y := ⟨_, rfl⟩
  rw [hy] at hcity
  have hymem : y ∈ S.picks v := hy ▸ List.getElem_mem hv1
  have hdmem : y ∈ S.drops (S.mate v 0).1 := List.mem_of_getElem? hcity
  rcases (by omega : y.val = 0 ∨ y.val = 1) with h0 | h1
  · -- At city 1 the pick-up weighs 6.
    obtain rfl : y = 0 := Fin.ext h0
    have h₁ := hmem Shuttle.db _ _ hymem
    have h₃ := hload v
    have h₄ := hcross v
    have h₅ := hC v
    have e : Shuttle.db 0 = 3 := rfl
    unfold Sched.load at h₃
    omega
  · -- At city 2 the drop-off weighs 6.
    obtain rfl : y = 1 := Fin.ext h1
    have h₁ := hmem Shuttle.d _ _ hdmem
    have h₃ := hload (S.mate v 0).1
    have h₄ := hcross (S.mate v 0).1
    have h₅ := hC (S.mate v 0).1
    have e : Shuttle.d 1 = 3 := rfl
    unfold Sched.load at h₃
    omega

/-- **Alignment cannot be dropped.** On the instance of Example 5.10, which satisfies (AΔ) and
whose two cities are crossed, the conclusion of Theorem 5.12 fails for `t = 3` and `p = 2`: the
plan of Example 5.10 has makespan 8, and no valid scheduled configuration with `2t − p = 4`
landings has closed form at most 8 (`Shuttle.lt_tmpl`). -/
theorem Shuttle.not_schedDominated : ¬ SchedDominated Shuttle.net 3 2 := by
  intro h
  obtain ⟨S, hv, hsize, -, -, htmpl⟩ := h (Shuttle.plan_feasible Shuttle.dc rfl)
  rw [Shuttle.plan_makespan] at htmpl
  exact absurd htmpl (not_le.mpr (Shuttle.lt_tmpl S hv hsize))

end ZenoFront
