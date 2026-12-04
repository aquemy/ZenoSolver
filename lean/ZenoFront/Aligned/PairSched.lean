/-
Copyright (c) 2026 Hother. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ZenoFront.Scheduled.DominationAll
public import ZenoFront.Mathlib.PartialInj

/-!
# From pairs to a scheduled configuration (Steps 3–5 of the aligned proof)

Step 2 of the aligned proof (`doc/theory/aligned-conjecture.md`, §6) leaves *pairs*: a hub
departure of the plan at time `σ` paired with a hub arrival at time `φ`, flown as one visit of a
central city `x` (`σ + dur(h, x) + dur(x, h') ≤ φ`), or *idle*, from a hub to itself, without a
city. This file is Steps 3–5 on such pairs alone (`PairSys`), whatever they come from:

* `nxt` sends a pair to the pair that starts where and when its end allows (the plan's
  succession at the hub). The `p` pairs without predecessor start the *planes*, tracks of `nxt`
  along which `σ ≤ φ ≤ σ ≤ …`; the other pairs lie on cycles of `nxt`, where these inequalities
  force `σ = φ`, so they weigh nothing, and they cross the hubs as often one way as the other
  (`PairSys.OK.loop_dep_eq_arr`, `PairSys.OK.loop_count`).
* Every passenger enters with a pair leaving `C_I` and exits with a pair arriving in `C_G`, at
  one city: the same pair (a crossing), or a drop-off and a pick-up with
  `σ + d_x + d̄_x ≤ φ` (a link, inequality (L) of Lemma 4.1).

`PairSys.OK.exists_sched`: such pairs give a valid scheduled configuration with `2t − p`
landings, taken among the cities of the pairs, and closed form at most the bound `M` on the
arrivals. Each pair with a city is flown as a visit (`PairSys.visit`): a drop-off leaves its city
on arrival and every other pair reaches its city as late as it can, so that (L) orders the
hand-off of a link. The planes' visits satisfy what Steps 3–6 of Theorem 5.3 need (`PlanesOK`),
with the visits of the cycles attached to one plane (`planesOK_withZero`), and
`exists_sched_of` (SchedBuild.lean) concludes; it does the shrinking of Step 5.

## Main results

* `ZenoFront.PairSys`, `ZenoFront.PairSys.OK`: pairs, as Step 2 leaves them.
* `ZenoFront.PairSys.OK.exists_sched`: **Steps 3–5**.
-/

@[expose] public section

namespace ZenoFront

open Finset

variable {n t p : ℕ} {κ : Type}

/-- The hub of a flag: `C_I` if true, `C_G` if false. -/
def flagLoc (b : Bool) : Loc n := if b then .ci else .cg

@[simp] theorem flagLoc_true : (flagLoc true : Loc n) = .ci := rfl

@[simp] theorem flagLoc_false : (flagLoc false : Loc n) = .cg := rfl

@[simp] theorem flagLoc_isCI (b : Bool) : (flagLoc b : Loc n).isCI = b := by cases b <;> rfl

@[simp] theorem flagLoc_isHub (b : Bool) : (flagLoc b : Loc n).isHub = true := by cases b <;> rfl

/-- The duration between the hub of a flag and a city: `d` at `C_I`, `d̄` at `C_G`. -/
def Network.flagDur (N : Network n) (b : Bool) (x : Fin n) : ℕ := if b then N.d x else N.dbar x

@[simp] theorem Network.flagDur_true (N : Network n) (x : Fin n) : N.flagDur true x = N.d x := rfl

@[simp] theorem Network.flagDur_false (N : Network n) (x : Fin n) :
    N.flagDur false x = N.dbar x := rfl

theorem Network.duration_flagLoc_city (N : Network n) (b : Bool) (x : Fin n) :
    N.duration (flagLoc b) (.city x) = some (N.flagDur b x) := by cases b <;> rfl

theorem Network.duration_city_flagLoc (N : Network n) (b : Bool) (x : Fin n) :
    N.duration (.city x) (flagLoc b) = some (N.flagDur b x) := by cases b <;> rfl

/-- **Pairs** (Step 2 of §6): a hub departure paired with a hub arrival. `sI` and `eI` say
whether the pair leaves, and arrives in, `C_I` (else `C_G`); `dep` and `arr` are its hub times;
`city` is the city it is flown through, if any; `nxt` is the next pair of the plane; `start k`
is the first pair of plane `k`; `ea` and `xb` are the passengers that enter and exit with it. -/
structure PairSys (n t p : ℕ) (κ : Type) where
  /-- The pair leaves `C_I` (else `C_G`). -/
  sI : κ → Bool
  /-- The pair arrives in `C_I` (else `C_G`). -/
  eI : κ → Bool
  /-- When the pair leaves its first hub. -/
  dep : κ → ℕ
  /-- When the pair arrives in its last hub. -/
  arr : κ → ℕ
  /-- The city the pair is flown through; none for an idle pair. -/
  city : κ → Option (Fin n)
  /-- The next pair of the plane. -/
  nxt : κ ≃. κ
  /-- The first pair of every plane. -/
  start : Fin p → κ
  /-- The passenger that enters with the pair. -/
  ea : κ → Option (Fin t)
  /-- The passenger that exits with the pair. -/
  xb : κ → Option (Fin t)

namespace PairSys

variable (Q : PairSys n t p κ)

/-- What Steps 3–5 need of the pairs. -/
structure OK (N : Network n) (M : ℕ) : Prop where
  /-- The next pair leaves the hub where the pair arrives. -/
  nxt_hub : ∀ a b, Q.nxt a = some b → Q.sI b = Q.eI a
  /-- The next pair leaves no earlier than the pair arrives. -/
  nxt_time : ∀ a b, Q.nxt a = some b → Q.arr a ≤ Q.dep b
  /-- A pair without next pair arrives in `C_G`. -/
  sink : ∀ a, Q.nxt a = none → Q.eI a = false
  /-- The pairs without predecessor are the first pairs of the planes. -/
  source : ∀ a, Q.nxt.symm a = none ↔ ∃ k, Q.start k = a
  start_inj : Function.Injective Q.start
  /-- The first pair of a plane leaves `C_I`. -/
  start_ci : ∀ k, Q.sI (Q.start k) = true
  /-- A pair with a city can be flown through it. -/
  flown : ∀ a x, Q.city a = some x →
    Q.dep a + N.flagDur (Q.sI a) x + N.flagDur (Q.eI a) x ≤ Q.arr a
  /-- A pair without city goes from a hub to itself. -/
  idle : ∀ a, Q.city a = none → Q.sI a = Q.eI a ∧ Q.dep a ≤ Q.arr a
  /-- Every pair arrives by `M`. -/
  bound : ∀ a, Q.arr a ≤ M
  /-- Every passenger enters with a pair `a` leaving `C_I` and exits with a pair `b` arriving in
  `C_G`, at one city `x`: the same pair, or a drop-off and a pick-up that satisfy (L). -/
  pax : ∀ π : Fin t, ∃ a b x, Q.ea a = some π ∧ Q.xb b = some π ∧ Q.city a = some x ∧
    Q.city b = some x ∧ Q.sI a = true ∧ Q.eI b = false ∧
    (a ≠ b → Q.eI a = true ∧ Q.sI b = false ∧ Q.dep a + N.d x + N.dbar x ≤ Q.arr b)

/-- **The visit of a pair** at city `x`: a drop-off (`C_I → x → C_I`) leaves at the pair's
departure and leaves `x` on arrival; every other pair arrives at the pair's arrival and reaches
`x` as late as it can. -/
def visit (N : Network n) (a : κ) (x : Fin n) : Visit n t Unit :=
  if Q.sI a && Q.eI a then
    (⟨⟨flagLoc (Q.sI a), .city x, Q.dep a, Q.dep a + N.flagDur (Q.sI a) x, Q.ea a⟩, ()⟩,
      ⟨⟨.city x, flagLoc (Q.eI a), Q.dep a + N.flagDur (Q.sI a) x,
        Q.dep a + N.flagDur (Q.sI a) x + N.flagDur (Q.eI a) x, Q.xb a⟩, ()⟩)
  else
    (⟨⟨flagLoc (Q.sI a), .city x, Q.arr a - N.flagDur (Q.eI a) x - N.flagDur (Q.sI a) x,
        Q.arr a - N.flagDur (Q.eI a) x, Q.ea a⟩, ()⟩,
      ⟨⟨.city x, flagLoc (Q.eI a), Q.arr a - N.flagDur (Q.eI a) x, Q.arr a, Q.xb a⟩, ()⟩)

/-- The visit of a pair, if it has a city. -/
def vis (N : Network n) (a : κ) : Option (Visit n t Unit) := (Q.city a).map (Q.visit N a)

variable {Q} {N : Network n} {M : ℕ}

theorem visit_spec {a : κ} {x : Fin n}
    (h : Q.dep a + N.flagDur (Q.sI a) x + N.flagDur (Q.eI a) x ≤ Q.arr a) :
    (Q.visit N a x).1.leg.src = flagLoc (Q.sI a) ∧ (Q.visit N a x).1.leg.dst = .city x ∧
      (Q.visit N a x).2.leg.src = .city x ∧ (Q.visit N a x).2.leg.dst = flagLoc (Q.eI a) ∧
      (Q.visit N a x).1.leg.pax = Q.ea a ∧ (Q.visit N a x).2.leg.pax = Q.xb a ∧
      Q.dep a ≤ (Q.visit N a x).1.leg.dep ∧
      (Q.visit N a x).1.leg.arr = (Q.visit N a x).1.leg.dep + N.flagDur (Q.sI a) x ∧
      (Q.visit N a x).2.leg.dep = (Q.visit N a x).1.leg.arr ∧
      (Q.visit N a x).2.leg.arr = (Q.visit N a x).2.leg.dep + N.flagDur (Q.eI a) x ∧
      (Q.visit N a x).2.leg.arr ≤ Q.arr a ∧
      (Q.sI a = true → Q.eI a = true → (Q.visit N a x).1.leg.dep = Q.dep a) ∧
      (Q.eI a = false → (Q.visit N a x).2.leg.arr = Q.arr a) := by
  unfold visit
  split
  · rename_i hB
    simp only [Bool.and_eq_true] at hB
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, le_rfl, rfl, rfl, rfl, h, fun _ _ => rfl, fun he => ?_⟩
    rw [hB.2] at he
    cases he
  · rename_i hB
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, rfl, ?_, le_rfl, fun h₁ h₂ => ?_, fun _ => rfl⟩
    · show Q.dep a ≤ Q.arr a - N.flagDur (Q.eI a) x - N.flagDur (Q.sI a) x
      omega
    · show Q.arr a - N.flagDur (Q.eI a) x =
        Q.arr a - N.flagDur (Q.eI a) x - N.flagDur (Q.sI a) x + N.flagDur (Q.sI a) x
      omega
    · show Q.arr a = Q.arr a - N.flagDur (Q.eI a) x + N.flagDur (Q.eI a) x
      omega
    · simp [h₁, h₂] at hB

theorem visit_locOK {a : κ} {x : Fin n}
    (h : Q.dep a + N.flagDur (Q.sI a) x + N.flagDur (Q.eI a) x ≤ Q.arr a) :
    LocOK N (Q.visit N a x) := by
  obtain ⟨h₁, h₂, h₃, h₄, -, -, -, h₈, h₉, h₁₀, -⟩ := visit_spec h
  exact ⟨by rw [h₁]; exact flagLoc_isHub _,
    ⟨_, by rw [h₁, h₂]; exact N.duration_flagLoc_city _ _, h₈⟩,
    ⟨_, by rw [h₃, h₄]; exact N.duration_city_flagLoc _ _, h₁₀⟩, ⟨x, h₂, h₃⟩, h₉.ge,
    by rw [h₄]; exact flagLoc_isHub _⟩

theorem visit_w {a : κ} {x : Fin n}
    (h : Q.dep a + N.flagDur (Q.sI a) x + N.flagDur (Q.eI a) x ≤ Q.arr a) :
    (Q.visit N a x).w = N.flagDur (Q.sI a) x + N.flagDur (Q.eI a) x := by
  obtain ⟨-, -, -, -, -, -, -, h₈, -, h₁₀, -⟩ := visit_spec h
  unfold Visit.w
  omega

theorem vis_eq_some {a : κ} {v : Visit n t Unit} (h : Q.vis N a = some v) :
    ∃ x, Q.city a = some x ∧ v = Q.visit N a x := by
  unfold vis at h
  cases hc : Q.city a with
  | none => simp [hc] at h
  | some x =>
    rw [hc] at h
    exact ⟨x, rfl, (Option.some.inj h).symm⟩

theorem OK.dep_le_arr (h : Q.OK N M) (a : κ) : Q.dep a ≤ Q.arr a := by
  cases hc : Q.city a with
  | none => exact (h.idle a hc).2
  | some x =>
    have := h.flown a x hc
    omega

/-- **Step 3, the planes.** Pairs that follow one another by `nxt` are flown as a chain of
visits, from the hub of the first pair to the hub where the last pair arrives. -/
theorem OK.tChain_vis (h : Q.OK N M) : ∀ (a : κ) (l : List κ),
    (a :: l).IsChain (fun a b => Q.nxt a = some b) → ∀ τ, τ ≤ Q.dep a →
    TChain N (flagLoc (Q.sI a), τ) ((a :: l).filterMap (Q.vis N)) ∧
      ∃ z, (a :: l).getLast? = some z ∧
        (tEnd (flagLoc (Q.sI a), τ) ((a :: l).filterMap (Q.vis N))).1 = flagLoc (Q.eI z)
  | a, [], _, τ, hτ => by
    cases hc : Q.city a with
    | none =>
      have hv : Q.vis N a = none := by simp [vis, hc]
      simp only [List.filterMap_cons_none hv, List.filterMap_nil, tChain_nil, tEnd_nil, true_and]
      exact ⟨a, rfl, by rw [(h.idle a hc).1]⟩
    | some x =>
      have hv : Q.vis N a = some (Q.visit N a x) := by simp [vis, hc]
      have hf := h.flown a x hc
      obtain ⟨h₁, -, -, h₄, -, -, h₇, -⟩ := visit_spec hf
      simp only [List.filterMap_cons_some hv, List.filterMap_nil, tChain_cons, tChain_nil,
        tEnd_cons, tEnd_nil, and_true]
      exact ⟨⟨h₁, hτ.trans h₇, visit_locOK hf⟩, a, rfl, h₄⟩
  | a, b :: l, hch, τ, hτ => by
    obtain ⟨hab, hch'⟩ := List.isChain_cons_cons.mp hch
    have hhub := h.nxt_hub a b hab
    have htime := h.nxt_time a b hab
    cases hc : Q.city a with
    | none =>
      have hv : Q.vis N a = none := by simp [vis, hc]
      obtain ⟨hi₁, hi₂⟩ := h.idle a hc
      obtain ⟨ih₁, z, hz, ih₂⟩ := h.tChain_vis b l hch' τ (by omega)
      rw [List.filterMap_cons_none hv, hi₁, ← hhub]
      exact ⟨ih₁, z, by rwa [List.getLast?_cons_cons], ih₂⟩
    | some x =>
      have hv : Q.vis N a = some (Q.visit N a x) := by simp [vis, hc]
      have hf := h.flown a x hc
      obtain ⟨h₁, -, -, h₄, -, -, h₇, -, -, -, h₁₁, -⟩ := visit_spec hf
      obtain ⟨ih₁, z, hz, ih₂⟩ := h.tChain_vis b l hch' (Q.visit N a x).2.leg.arr (by omega)
      rw [List.filterMap_cons_some hv, tChain_cons, tEnd_cons]
      have hnext : (Q.visit N a x).tnext = (flagLoc (Q.sI b), (Q.visit N a x).2.leg.arr) := by
        rw [Visit.tnext, h₄, hhub]
      rw [hnext]
      exact ⟨⟨⟨h₁, hτ.trans h₇, visit_locOK hf⟩, ih₁⟩, z, by rwa [List.getLast?_cons_cons], ih₂⟩

theorem sum_landCost_legsOf_vis (c : Fin n → ℕ) (hfl : ∀ a x, Q.city a = some x →
    Q.dep a + N.flagDur (Q.sI a) x + N.flagDur (Q.eI a) x ≤ Q.arr a) : ∀ l : List κ,
    ((legsOf (l.filterMap (Q.vis N))).map fun ℓ => landCost c ℓ.leg).sum =
      (l.map fun a => (Q.city a).elim 0 c).sum
  | [] => rfl
  | a :: l => by
    have ih := sum_landCost_legsOf_vis c hfl l
    cases hc : Q.city a with
    | none =>
      have hv : Q.vis N a = none := by simp [vis, hc]
      rw [List.filterMap_cons_none hv, ih]
      simp [hc]
    | some x =>
      have hv : Q.vis N a = some (Q.visit N a x) := by simp [vis, hc]
      obtain ⟨-, h₂, -, h₄, -⟩ := visit_spec (hfl a x hc)
      have e₁ : landCost c (Q.visit N a x).1.leg = c x := by simp [landCost, h₂]
      have e₂ : landCost c (Q.visit N a x).2.leg = 0 := by
        unfold landCost
        rw [h₄]
        cases Q.eI a <;> rfl
      rw [List.filterMap_cons_some hv, legsOf_cons, List.map_cons, List.map_cons, List.sum_cons,
        List.sum_cons, ih, e₁, e₂]
      simp [hc]

theorem countP_isA_vis (hid : ∀ a, Q.city a = none → Q.sI a = Q.eI a) (hfl : ∀ a x,
    Q.city a = some x → Q.dep a + N.flagDur (Q.sI a) x + N.flagDur (Q.eI a) x ≤ Q.arr a) :
    ∀ l : List κ, (l.filterMap (Q.vis N)).countP Visit.isA =
      (l.map fun a => if Q.sI a = true ∧ Q.eI a = false then 1 else 0).sum
  | [] => rfl
  | a :: l => by
    have ih := countP_isA_vis hid hfl l
    cases hc : Q.city a with
    | none =>
      have hv : Q.vis N a = none := by simp [vis, hc]
      have := hid a hc
      rw [List.filterMap_cons_none hv, ih, List.map_cons, List.sum_cons]
      cases hs : Q.sI a <;> simp_all
    | some x =>
      have hv : Q.vis N a = some (Q.visit N a x) := by simp [vis, hc]
      obtain ⟨h₁, -, -, h₄, -⟩ := visit_spec (hfl a x hc)
      rw [List.filterMap_cons_some hv, List.countP_cons, ih, List.map_cons, List.sum_cons]
      simp only [Visit.isA, h₁, h₄, flagLoc_isCI]
      cases Q.sI a <;> cases Q.eI a <;> simp
      omega

theorem countP_isAbar_vis (hid : ∀ a, Q.city a = none → Q.sI a = Q.eI a) (hfl : ∀ a x,
    Q.city a = some x → Q.dep a + N.flagDur (Q.sI a) x + N.flagDur (Q.eI a) x ≤ Q.arr a) :
    ∀ l : List κ, (l.filterMap (Q.vis N)).countP Visit.isAbar =
      (l.map fun a => if Q.sI a = false ∧ Q.eI a = true then 1 else 0).sum
  | [] => rfl
  | a :: l => by
    have ih := countP_isAbar_vis hid hfl l
    cases hc : Q.city a with
    | none =>
      have hv : Q.vis N a = none := by simp [vis, hc]
      have := hid a hc
      rw [List.filterMap_cons_none hv, ih, List.map_cons, List.sum_cons]
      cases hs : Q.sI a <;> simp_all
    | some x =>
      have hv : Q.vis N a = some (Q.visit N a x) := by simp [vis, hc]
      obtain ⟨h₁, -, -, h₄, -⟩ := visit_spec (hfl a x hc)
      rw [List.filterMap_cons_some hv, List.countP_cons, ih, List.map_cons, List.sum_cons]
      simp only [Visit.isAbar, h₁, h₄, flagLoc_isCI]
      cases Q.sI a <;> cases Q.eI a <;> simp
      omega

variable [Fintype κ]

/-- **Step 3, the loops.** Around a cycle of `nxt`, `σ ≤ φ ≤ σ ≤ …` comes back to its start, so
every pair of a cycle has `σ = φ`. -/
theorem OK.loop_dep_eq_arr (h : Q.OK N M) {a : κ} (ha : ¬ OnTrack Q.nxt a) :
    Q.dep a = Q.arr a := by
  classical
  have h₁ : ∀ b ∈ univ.filter (fun a => ¬ OnTrack Q.nxt a), Q.dep b ≤ Q.arr b :=
    fun b _ => h.dep_le_arr b
  have h₂ : ∑ b ∈ univ.filter (fun a => ¬ OnTrack Q.nxt a), Q.arr b ≤
      ∑ b ∈ univ.filter (fun a => ¬ OnTrack Q.nxt a), Q.dep b := by
    rw [← sum_not_onTrack (f := Q.nxt) Q.dep]
    refine Finset.sum_le_sum fun b hb => ?_
    obtain ⟨c, hc, -⟩ := exists_succ_of_not_onTrack (Finset.mem_filter.mp hb).2
    rw [hc]
    exact h.nxt_time b c hc
  exact (Finset.sum_eq_sum_iff_of_le h₁).mp (le_antisymm (Finset.sum_le_sum h₁) h₂) a
    (Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩)

/-- **Step 3, the loops.** Each pair of a cycle leaves the hub where the previous one arrives,
so the cycles have as many pairs from `C_I` to `C_G` as from `C_G` to `C_I`. -/
theorem OK.loop_count (h : Q.OK N M) [DecidablePred fun a => ¬ OnTrack Q.nxt a] :
    ∑ a ∈ univ.filter (fun a => ¬ OnTrack Q.nxt a),
        (if Q.sI a = true ∧ Q.eI a = false then 1 else 0) =
      ∑ a ∈ univ.filter (fun a => ¬ OnTrack Q.nxt a),
        (if Q.sI a = false ∧ Q.eI a = true then 1 else 0) := by
  have key : ∑ a ∈ univ.filter (fun a => ¬ OnTrack Q.nxt a), (Q.eI a).toNat =
      ∑ a ∈ univ.filter (fun a => ¬ OnTrack Q.nxt a), (Q.sI a).toNat := by
    rw [← sum_not_onTrack (f := Q.nxt) fun a => (Q.sI a).toNat]
    refine Finset.sum_congr rfl fun b hb => ?_
    obtain ⟨c, hc, -⟩ := exists_succ_of_not_onTrack (Finset.mem_filter.mp hb).2
    rw [hc, Option.elim_some, h.nxt_hub b c hc]
  have hpt : ∀ a, (if Q.sI a = true ∧ Q.eI a = false then 1 else 0) + (Q.eI a).toNat =
      (if Q.sI a = false ∧ Q.eI a = true then 1 else 0) + (Q.sI a).toNat := fun a => by
    cases Q.sI a <;> cases Q.eI a <;> simp
  have hsum := Finset.sum_congr (s₁ := univ.filter (fun a => ¬ OnTrack Q.nxt a)) rfl
    fun a _ => hpt a
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
  omega

/-- **Steps 3–5.** Pairs as Step 2 leaves them, on `p ≥ 1` planes with `p ≤ t`, give a valid
scheduled configuration with `2t − p` landings and closed form at most `M`. Its landings are
taken among the cities of the pairs: for every cost function, it costs at most the cities of the
pairs, with the same configuration. -/
theorem OK.exists_sched [DecidableEq κ] (h : Q.OK N M) (hp : 0 < p) (hpt : p ≤ t) :
    ∃ S : Sched n p, S.Valid ∧ S.size = 2 * t - p ∧
      (∀ c : Fin n → ℕ, S.cost c ≤ ∑ a, (Q.city a).elim 0 c) ∧ S.tmpl N.d N.dbar ≤ M := by
  classical
  have ht : 0 < t := by omega
  choose a b x hea hxb hca hcb hsa heb hlink using h.pax
  set k₀ : Fin p := ⟨0, hp⟩ with hk₀
  set R : Fin p → List (Visit n t Unit) :=
    fun k => (walk Q.nxt (Q.start k)).filterMap (Q.vis N) with hR
  set Lp : List κ := (univ.filter fun a => ¬ OnTrack Q.nxt a).toList with hLp
  set Z : List (Visit n t Unit) := Lp.filterMap (Q.vis N) with hZ
  have hmemLp : ∀ a, a ∈ Lp ↔ ¬ OnTrack Q.nxt a := fun a => by simp [hLp]
  have htrack : ∀ k, OnTrack Q.nxt (Q.start k) :=
    fun k => onTrack_of_source ((h.source _).mpr ⟨k, rfl⟩)
  -- The planes are routes of visits.
  have hroute : ∀ k, TRoute N (R k) := fun k => by
    obtain ⟨l, hl⟩ := List.head?_eq_some_iff.mp (walk_head? (htrack k))
    have hch := walk_isChain (htrack k)
    obtain ⟨z', hz', hnz'⟩ := walk_getLast? (htrack k)
    rw [hl] at hch hz'
    obtain ⟨hc, z, hz, hend⟩ := h.tChain_vis (Q.start k) l hch 0 (Nat.zero_le _)
    obtain rfl : z = z' := Option.some.inj (hz.symm.trans hz')
    rw [h.start_ci k] at hc hend
    have hRk : R k = (Q.start k :: l).filterMap (Q.vis N) := by simp only [hR, hl]
    rw [hRk]
    exact ⟨hc, hend.trans (by rw [h.sink z hnz']; rfl)⟩
  have hM : ∀ k, ∀ v ∈ R k, v.2.leg.arr ≤ M := fun k v hv => by
    obtain ⟨a', -, ha'⟩ := List.mem_filterMap.mp hv
    obtain ⟨y, hy, rfl⟩ := vis_eq_some ha'
    exact (visit_spec (h.flown a' y hy)).2.2.2.2.2.2.2.2.2.2.1.trans (h.bound a')
  -- The pairs of the cycles weigh nothing.
  have hZ' : ∀ v ∈ Z, LocOK N v ∧ v.w = 0 ∧ v.2.leg.arr ≤ M := fun v hv => by
    obtain ⟨a', ha'Lp, ha'⟩ := List.mem_filterMap.mp hv
    obtain ⟨y, hy, rfl⟩ := vis_eq_some ha'
    have hf := h.flown a' y hy
    have hloop := h.loop_dep_eq_arr ((hmemLp a').mp ha'Lp)
    refine ⟨visit_locOK hf, ?_, (visit_spec hf).2.2.2.2.2.2.2.2.2.2.1.trans (h.bound a')⟩
    rw [visit_w hf]
    omega
  have hZA : Z.countP Visit.isA = Z.countP Visit.isAbar := by
    rw [hZ, countP_isA_vis (fun a ha => (h.idle a ha).1) h.flown,
      countP_isAbar_vis (fun a ha => (h.idle a ha).1) h.flown, hLp, Finset.sum_map_toList,
      Finset.sum_map_toList]
    exact h.loop_count
  have hplanes := planesOK_withZero hroute hZ' hZA hM k₀
  -- Every pair with a city is a visit of some plane.
  have hcover : ∀ a' y, Q.city a' = some y → ∃ u, Q.visit N a' y ∈ withZero R Z k₀ u := by
    intro a' y hy
    have hv : Q.vis N a' = some (Q.visit N a' y) := by simp [vis, hy]
    refine mem_withZero.mpr ?_
    by_cases hon : OnTrack Q.nxt a'
    · obtain ⟨s, hs, hsa'⟩ := hon
      obtain ⟨k, rfl⟩ := (h.source s).mp hs
      exact Or.inl ⟨k, List.mem_filterMap.mpr ⟨a', (mem_walk (htrack k)).mpr hsa', hv⟩⟩
    · exact Or.inr (List.mem_filterMap.mpr ⟨a', (hmemLp a').mpr hon, hv⟩)
  -- The passengers' two flights.
  set ℓα : Fin t → KLeg n t Unit := fun π => (Q.visit N (a π) (x π)).1 with hℓα
  set ℓβ : Fin t → KLeg n t Unit := fun π => (Q.visit N (b π) (x π)).2 with hℓβ
  have hspa := fun π => visit_spec (h.flown (a π) (x π) (hca π))
  have hspb := fun π => visit_spec (h.flown (b π) (x π) (hcb π))
  have hends : PaxEnds ℓα ℓβ :=
    ⟨fun π => (hspa π).2.2.2.2.1.trans (hea π), fun π => (hspb π).2.2.2.2.2.1.trans (hxb π),
      fun π => by rw [(hspa π).1, hsa π]; rfl, fun π => by rw [(hspb π).2.2.2.1, heb π]; rfl,
      fun π => ⟨x π, (hspa π).2.1, (hspb π).2.2.1⟩⟩
  have hord : ∀ π, ∃ (u : Fin p) (i : Fin (withZero R Z k₀ u).length) (v : Fin p)
      (j : Fin (withZero R Z k₀ v).length),
      (withZero R Z k₀ u)[i].1 = ℓα π ∧ (withZero R Z k₀ v)[j].2 = ℓβ π ∧
      ((⟨u, i⟩ : (k : Fin p) × Fin (withZero R Z k₀ k).length) ≠ ⟨v, j⟩ →
        (withZero R Z k₀ u)[i].2.leg.dep ≤ (withZero R Z k₀ v)[j].1.leg.arr) := by
    intro π
    obtain ⟨u, hu⟩ := hcover (a π) (x π) (hca π)
    obtain ⟨i, hi, hie⟩ := List.mem_iff_getElem.mp hu
    by_cases hab : a π = b π
    · refine ⟨u, ⟨i, hi⟩, u, ⟨i, hi⟩, ?_, ?_, fun hne => absurd rfl hne⟩
      · show ((withZero R Z k₀ u)[i]).1 = ℓα π
        rw [hie]
      · show ((withZero R Z k₀ u)[i]).2 = ℓβ π
        rw [hie, hℓβ, hab]
    · obtain ⟨v, hv⟩ := hcover (b π) (x π) (hcb π)
      obtain ⟨j, hj, hje⟩ := List.mem_iff_getElem.mp hv
      refine ⟨u, ⟨i, hi⟩, v, ⟨j, hj⟩, ?_, ?_, fun _ => ?_⟩
      · show ((withZero R Z k₀ u)[i]).1 = ℓα π
        rw [hie]
      · show ((withZero R Z k₀ v)[j]).2 = ℓβ π
        rw [hje]
      · show ((withZero R Z k₀ u)[i]).2.leg.dep ≤ ((withZero R Z k₀ v)[j]).1.leg.arr
        rw [hie, hje]
        obtain ⟨hea', hsb', hL⟩ := hlink π hab
        obtain ⟨-, -, -, -, -, -, -, a₈, a₉, -, -, a₁₂, -⟩ := hspa π
        obtain ⟨-, -, -, -, -, -, -, -, b₉, b₁₀, -, -, b₁₃⟩ := hspb π
        have a₁₂' := a₁₂ (hsa π) hea'
        have b₁₃' := b₁₃ (heb π)
        rw [hsa π] at a₈
        rw [heb π] at b₁₀
        simp only [Network.flagDur_true, Network.flagDur_false] at a₈ b₁₀
        omega
  obtain ⟨S, hS, hsize, -, hcost, htmpl⟩ := exists_sched_of hplanes hends hord hpt (x ⟨0, ht⟩)
  refine ⟨S, hS, hsize, fun c => (hcost c).trans ?_, htmpl⟩
  -- The landing cost of the visits is the cost of the cities of distinct pairs.
  set cc : κ → ℕ := fun a => (Q.city a).elim 0 c with hcc
  have hsumR : ((allK R).map fun ℓ => landCost c ℓ.leg).sum =
      ∑ k, ∑ a' ∈ (walk Q.nxt (Q.start k)).toFinset, cc a' := by
    unfold allK
    rw [sum_map_sum_coe]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hR, sum_landCost_legsOf_vis c h.flown, List.sum_toFinset _ (walk_nodup (htrack k))]
  have hsumZ : ((legsOf Z : Multiset (KLeg n t Unit)).map fun ℓ => landCost c ℓ.leg).sum =
      ∑ a' ∈ univ.filter (fun a => ¬ OnTrack Q.nxt a), cc a' := by
    rw [Multiset.map_coe, Multiset.sum_coe, hZ, sum_landCost_legsOf_vis c h.flown, hLp,
      Finset.sum_map_toList]
  have hdisj : (↑(univ : Finset (Fin p)) : Set (Fin p)).PairwiseDisjoint
      fun k => (walk Q.nxt (Q.start k)).toFinset := by
    intro k _ k' _ hkk'
    rw [Function.onFun, Finset.disjoint_left]
    intro a' ha' ha''
    rw [List.mem_toFinset] at ha' ha''
    exact hkk' (h.start_inj (source_eq_of_mem_walk ((h.source _).mpr ⟨k, rfl⟩)
      ((h.source _).mpr ⟨k', rfl⟩) ha' ha''))
  have hdisj' : Disjoint (univ.biUnion fun k => (walk Q.nxt (Q.start k)).toFinset)
      (univ.filter fun a => ¬ OnTrack Q.nxt a) := by
    rw [Finset.disjoint_left]
    intro a' ha' ha''
    obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.mp ha'
    exact (Finset.mem_filter.mp ha'').2
      ((htrack k).reach ((mem_walk (htrack k)).mp (List.mem_toFinset.mp hk)))
  rw [allK_withZero, Multiset.map_add, Multiset.sum_add, hsumR, hsumZ, ← Finset.sum_biUnion hdisj,
    ← Finset.sum_union hdisj']
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

end PairSys

end ZenoFront
