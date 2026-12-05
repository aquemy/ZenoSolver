/-
Copyright (c) 2026 Hother. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ZenoFront.Threads.GraphPlan
public import ZenoFront.Threads.ConfigPax

/-!
# The passengers of a thread configuration on a flight graph (Theorem 4.2(a) of the graph paper)

The legs of a plane of a configuration are cut by its flights into its *ways*
(`GThreadConfig.Seg`). The flights are empty. The passenger who rides the way that ends at the
origin of the flight `(κ, i + 1)` gets off there and is taken by the plane that lands with the
flight `(κ, i)`: this is a partial injection on the ways (`GThreadConfig.Valid.next`), and the
timetable says that the passenger is there before that plane leaves. The ways without previous
way are the first way of every plane and the way after the last flight of every route: they are
the `p + r` passengers, each carried along its track, which ends in `C_G`. A way on no track is
flown empty.

This is the argument of `ConfigPax.lean` (Theorem 5.24(a) of the note). There a way has at most
two flights; here it is a walk of any length, and a way may have no flight, also several in a
row on one track: such a way gives no leg, and the track goes on.

## Main definitions

* `ZenoFront.GThreadConfig.Seg`: the ways of the planes.
* `ZenoFront.GThreadConfig.Valid.next`: the way on which the passenger of a way goes on.
* `ZenoFront.GThreadConfig.Valid.paxOf`: the passenger of a way.

## Main results

* `ZenoFront.GThreadConfig.exists_plan`: **Theorem 4.2(a)**. A valid thread configuration on a
  flight graph with a timetable is flown by a feasible plan with `p + r` passengers, its
  landings, and the latest arrival of the timetable as makespan. Nothing is assumed on the
  graph.
-/

@[expose] public section

namespace ZenoFront

open Finset

variable {n p r t : ℕ}

namespace GThreadConfig

variable (K : GThreadConfig n p r)

/-! ### The ways of a plane -/

/-- Where the `j`-th way of plane `k` starts: `C_I`, or the destination of its `j`-th flight. -/
def wayFrom (k : Fin p) : ℕ → Loc n
  | 0 => .ci
  | j + 1 =>
    match (K.block k)[j]? with
    | some f => K.dest f
    | none => .ci

/-- When the `j`-th way of plane `k` starts: `0`, or the arrival of its `j`-th flight. -/
def wayStart (U : FlightGraph n) (dep : Fin r × ℕ → ℕ) (k : Fin p) : ℕ → ℕ
  | 0 => 0
  | j + 1 =>
    match (K.block k)[j]? with
    | some f => dep f + K.len U f
    | none => 0

/-- Where the `j`-th way of plane `k` ends: the origin of its next flight, or `C_G`. -/
def wayTo (k : Fin p) (j : ℕ) : Loc n :=
  match (K.block k)[j]? with
  | some f => K.orig f
  | none => .cg

/-- When the `j`-th way of plane `k` has to be over: the departure of its next flight. -/
def wayDue (U : FlightGraph n) (dep : Fin r × ℕ → ℕ) (k : Fin p) (j : ℕ) : ℕ :=
  match (K.block k)[j]? with
  | some f => dep f
  | none => K.wayStart U dep k j + pathDur U (K.wayFrom k j :: K.way k j)

/-- The legs of the `j`-th way of plane `k`. -/
def wayLegs (U : FlightGraph n) (dep : Fin r × ℕ → ℕ) (k : Fin p) (lab : ℕ → Option (Fin t))
    (j : ℕ) : List (Leg n t) :=
  pathLegs U (lab j) (K.wayFrom k j) (K.wayStart U dep k j) (K.way k j)

variable {K} {U : FlightGraph n} {dep : Fin r × ℕ → ℕ} (k : Fin p) (lab : ℕ → Option (Fin t))

/-- The legs of a plane from its `j`-th way on: that way, and after its next flight the rest. -/
theorem blockLegs_drop (j : ℕ) :
    K.blockLegs U dep k lab (K.wayFrom k j) (K.wayStart U dep k j) j ((K.block k).drop j) =
      K.wayLegs U dep k lab j ++
        match (K.block k)[j]? with
        | some f => ⟨K.orig f, K.dest f, dep f, dep f + K.len U f, none⟩ ::
            K.blockLegs U dep k lab (K.wayFrom k (j + 1)) (K.wayStart U dep k (j + 1)) (j + 1)
              ((K.block k).drop (j + 1))
        | none => [] := by
  cases h : (K.block k)[j]? with
  | none =>
    rw [List.drop_eq_nil_of_le (List.getElem?_eq_none_iff.mp h)]
    simp [blockLegs, wayLegs]
  | some f =>
    obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp h
    rw [← List.getElem_cons_drop hj]
    simp [blockLegs, wayLegs, wayFrom, wayStart, h]

/-- The legs of a plane that carry the passenger `π`, from its `j`-th way on: the ways with that
passenger. -/
theorem filter_blockLegs_drop (π : Fin t) : ∀ (m j : ℕ), (K.block k).length - j = m →
    j ≤ (K.block k).length →
    (K.blockLegs U dep k lab (K.wayFrom k j) (K.wayStart U dep k j) j
      ((K.block k).drop j)).filter (fun ℓ => decide (ℓ.pax = some π)) =
      (List.range' j (m + 1)).flatMap fun i =>
        if lab i = some π then K.wayLegs U dep k lab i else []
  | 0, j, hm, hj => by
    have h : (K.block k)[j]? = none := List.getElem?_eq_none (by omega)
    rw [blockLegs_drop, h]
    simp [wayLegs, filter_pathLegs]
  | m + 1, j, hm, hj => by
    have hlt : j < (K.block k).length := by omega
    have h : (K.block k)[j]? = some (K.block k)[j] := List.getElem?_eq_getElem hlt
    rw [blockLegs_drop, h, List.range'_succ, List.flatMap_cons, List.filter_append,
      List.filter_cons_of_neg (by simp),
      filter_blockLegs_drop π m (j + 1) (by omega) (by omega)]
    simp [wayLegs, filter_pathLegs]

/-- The planes can fly their blocks from every way on. -/
theorem IsTimetable.blockOK_drop (hdep : K.IsTimetable U dep) : ∀ j : ℕ,
    K.BlockOK U dep k (K.wayFrom k j) (K.wayStart U dep k j) j ((K.block k).drop j)
  | 0 => hdep.block k
  | j + 1 => by
    have ih := hdep.blockOK_drop j
    cases h : (K.block k)[j]? with
    | none =>
      rw [List.drop_eq_nil_of_le (by have := List.getElem?_eq_none_iff.mp h; omega)]
      trivial
    | some f =>
      obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp h
      rw [← List.getElem_cons_drop hj] at ih
      simpa [wayFrom, wayStart, h] using ih.2

/-- Every way is over when its next flight leaves. -/
theorem IsTimetable.wayStart_add_pathDur_le (hdep : K.IsTimetable U dep) (j : ℕ) :
    K.wayStart U dep k j + pathDur U (K.wayFrom k j :: K.way k j) ≤ K.wayDue U dep k j := by
  have ih := hdep.blockOK_drop k j
  cases h : (K.block k)[j]? with
  | none => simp [wayDue, h]
  | some f =>
    obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp h
    rw [← List.getElem_cons_drop hj] at ih
    simpa [wayDue, h] using ih.1

/-- The ways of a plane are simple paths from every way on. -/
theorem Valid.waysOK_drop (hK : K.Valid U) : ∀ j : ℕ, j ≤ (K.block k).length →
    K.WaysOK U k (K.wayFrom k j) j ((K.block k).drop j)
  | 0, _ => hK.ways k
  | j + 1, hj => by
    have ih := hK.waysOK_drop j (by omega)
    have hlt : j < (K.block k).length := by omega
    have h : (K.block k)[j]? = some (K.block k)[j] := List.getElem?_eq_getElem hlt
    rw [← List.getElem_cons_drop hlt] at ih
    simpa [wayFrom, h] using ih.2

/-- **Every way of a plane is a simple path of the graph**, from where the plane is to the
origin of its next flight, or to `C_G`. -/
theorem Valid.isWay_way (hK : K.Valid U) {j : ℕ} (hj : j ≤ (K.block k).length) :
    U.IsWay (K.wayFrom k j) (K.way k j) (K.wayTo k j) := by
  have ih := hK.waysOK_drop k j hj
  cases h : (K.block k)[j]? with
  | none =>
    rw [List.drop_eq_nil_of_le (List.getElem?_eq_none_iff.mp h)] at ih
    have hto : K.wayTo k j = .cg := by simp [wayTo, h]
    rw [hto]
    exact ih
  | some f =>
    obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp h
    rw [← List.getElem_cons_drop hlt] at ih
    have hto : K.wayTo k j = K.orig (K.block k)[j] := by simp [wayTo, h]
    rw [hto]
    exact ih.1

/-! ### The passengers -/

variable (K) in
/-- The ways of the planes: the plane and the number of flights it has flown. -/
abbrev Seg := (k : Fin p) × Fin ((K.block k).length + 1)

theorem Seg.ext' {σ σ' : K.Seg} (h₁ : σ.1 = σ'.1) (h₂ : σ.2.val = σ'.2.val) : σ = σ' := by
  obtain ⟨k, j⟩ := σ
  obtain ⟨k', j'⟩ := σ'
  dsimp only at h₁ h₂
  subst h₁
  exact congrArg _ (Fin.ext h₂)

namespace Valid

variable (hK : K.Valid U)

/-- The way on which the passenger of a way goes on: the passenger left at the origin of the
flight `(κ, i + 1)` is taken by the plane that lands with the flight `(κ, i)`. -/
noncomputable def next : K.Seg ≃. K.Seg :=
  pequivOfRel (fun σ σ' => ∃ (κ : Fin r) (i j' : ℕ), (K.block σ.1)[σ.2.val]? = some (κ, i + 1) ∧
      σ'.2.val = j' + 1 ∧ (K.block σ'.1)[j']? = some (κ, i))
    (fun σ σ₁ σ₂ ⟨κ, i, j₁, h, h₁, h₁'⟩ ⟨κ', i', j₂, h', h₂, h₂'⟩ => by
      obtain ⟨rfl, hi⟩ := Prod.mk.inj (Option.some.inj (h.symm.trans h'))
      obtain rfl : i = i' := by omega
      obtain ⟨hk, hj⟩ := hK.getElem?_inj h₁' h₂'
      exact Seg.ext' hk (by omega))
    (fun σ₁ σ₂ σ ⟨κ, i, j, h₁, hj, h⟩ ⟨κ', i', j', h₂, hj', h'⟩ => by
      obtain rfl : j = j' := by omega
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (h.symm.trans h'))
      obtain ⟨hk, hj⟩ := hK.getElem?_inj h₁ h₂
      exact Seg.ext' hk hj)

theorem next_eq_some {σ σ' : K.Seg} : hK.next σ = some σ' ↔
    ∃ (κ : Fin r) (i j' : ℕ), (K.block σ.1)[σ.2.val]? = some (κ, i + 1) ∧
      σ'.2.val = j' + 1 ∧ (K.block σ'.1)[j']? = some (κ, i) :=
  pequivOfRel_eq_some

/-- The way after the last flight of a route. -/
noncomputable def lastSeg (κ : Fin r) : K.Seg :=
  have h := hK.exists_getElem? (K.skel.mem_flights.mpr (le_refl (K.route κ).length) :
    (κ, (K.route κ).length) ∈ K.flights)
  ⟨h.choose, ⟨h.choose_spec.choose + 1, by
    have := (List.getElem?_eq_some_iff.mp h.choose_spec.choose_spec).1
    omega⟩⟩

theorem lastSeg_spec (κ : Fin r) : ∃ j, (hK.lastSeg κ).2.val = j + 1 ∧
    (K.block (hK.lastSeg κ).1)[j]? = some (κ, (K.route κ).length) :=
  ⟨_, rfl, (hK.exists_getElem? (K.skel.mem_flights.mpr (le_refl (K.route κ).length) :
    (κ, (K.route κ).length) ∈ K.flights)).choose_spec.choose_spec⟩

/-- The way on which a passenger starts: the first way of a plane for the first `p` passengers,
the way after the last flight of a route for the others. -/
noncomputable def srcSeg : Fin (p + r) → K.Seg :=
  Fin.addCases (fun k => ⟨k, 0⟩) hK.lastSeg

@[simp] theorem srcSeg_castAdd (k : Fin p) : hK.srcSeg (Fin.castAdd r k) = ⟨k, 0⟩ :=
  Fin.addCases_left _

@[simp] theorem srcSeg_natAdd (κ : Fin r) : hK.srcSeg (Fin.natAdd p κ) = hK.lastSeg κ :=
  Fin.addCases_right _

theorem srcSeg_injective : Function.Injective hK.srcSeg := by
  intro π π' h
  induction π using Fin.addCases with
  | left k =>
    induction π' using Fin.addCases with
    | left k' =>
      rw [srcSeg_castAdd, srcSeg_castAdd] at h
      have := congrArg Sigma.fst h
      dsimp only at this
      rw [this]
    | right κ' =>
      rw [srcSeg_castAdd, srcSeg_natAdd] at h
      obtain ⟨j, hj, -⟩ := hK.lastSeg_spec κ'
      rw [← h] at hj
      simp at hj
  | right κ =>
    induction π' using Fin.addCases with
    | left k' =>
      rw [srcSeg_castAdd, srcSeg_natAdd] at h
      obtain ⟨j, hj, -⟩ := hK.lastSeg_spec κ
      rw [h] at hj
      simp at hj
    | right κ' =>
      rw [srcSeg_natAdd, srcSeg_natAdd] at h
      obtain ⟨j, hj, hf⟩ := hK.lastSeg_spec κ
      obtain ⟨j', hj', hf'⟩ := hK.lastSeg_spec κ'
      rw [h] at hj hf
      obtain rfl : j = j' := by omega
      rw [(Prod.mk.inj (Option.some.inj (hf.symm.trans hf'))).1]

/-- No way comes before the way on which a passenger starts. -/
theorem next_symm_srcSeg (π : Fin (p + r)) : hK.next.symm (hK.srcSeg π) = none := by
  induction π using Fin.addCases with
  | left k =>
    rw [srcSeg_castAdd, next, pequivOfRel_symm_eq_none]
    rintro σ ⟨κ, i, j', -, hj', -⟩
    simp at hj'
  | right κ' =>
    rw [srcSeg_natAdd, next, pequivOfRel_symm_eq_none]
    rintro σ ⟨κ, i, j', h, hj', h'⟩
    obtain ⟨j, hj, hf⟩ := hK.lastSeg_spec κ'
    obtain rfl : j = j' := by omega
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hf.symm.trans h'))
    have := K.skel.mem_flights.mp (hK.mem_flights_of_getElem? h)
    simp [skel] at this

theorem wayFrom_srcSeg (π : Fin (p + r)) :
    K.wayFrom (hK.srcSeg π).1 (hK.srcSeg π).2.val = .ci := by
  induction π using Fin.addCases with
  | left k =>
    rw [srcSeg_castAdd]
    rfl
  | right κ =>
    rw [srcSeg_natAdd]
    obtain ⟨j, hj, hf⟩ := hK.lastSeg_spec κ
    rw [hj, wayFrom, hf]
    exact K.skel.dest_eq_ci (le_refl _)

open Classical in
/-- The passenger of a way: the one whose track passes through it, if there is one. -/
noncomputable def paxOf (σ : K.Seg) : Option (Fin (p + r)) :=
  if h : ∃ π, Reach hK.next (hK.srcSeg π) σ then some h.choose else none

theorem paxOf_eq_some {σ : K.Seg} {π : Fin (p + r)} :
    hK.paxOf σ = some π ↔ Reach hK.next (hK.srcSeg π) σ := by
  unfold paxOf
  constructor
  · intro h
    split_ifs at h with h'
    obtain rfl := Option.some.inj h
    exact h'.choose_spec
  · intro h
    have h' : ∃ π, Reach hK.next (hK.srcSeg π) σ := ⟨π, h⟩
    simp only [h', ↓reduceDIte]
    congr 1
    apply hK.srcSeg_injective
    rcases Reach.total_left h'.choose_spec h with h'' | h''
    · exact h''.eq_of_source (hK.next_symm_srcSeg π)
    · exact (h''.eq_of_source (hK.next_symm_srcSeg _)).symm

/-- The passenger of the `j`-th way of plane `k`. -/
noncomputable def paxAt (k : Fin p) (j : ℕ) : Option (Fin (p + r)) :=
  if h : j < (K.block k).length + 1 then hK.paxOf ⟨k, ⟨j, h⟩⟩ else none

theorem paxAt_val (σ : K.Seg) : hK.paxAt σ.1 σ.2.val = hK.paxOf σ := by
  simp [paxAt, σ.2.isLt]

variable (dep) in
/-- The legs of a way, with its passenger. -/
noncomputable def segLegs (σ : K.Seg) : List (Leg n (p + r)) :=
  K.wayLegs U dep σ.1 (hK.paxAt σ.1) σ.2.val

/-- The legs of a way are a route from where it starts to where it ends, over when its next
flight leaves. -/
theorem segLegs_spec (hdep : K.IsTimetable U dep) (σ : K.Seg) :
    IsRoute (K.wayFrom σ.1 σ.2.val) (K.wayStart U dep σ.1 σ.2.val) (hK.segLegs dep σ) ∧
      finalLoc (K.wayFrom σ.1 σ.2.val) (hK.segLegs dep σ) = K.wayTo σ.1 σ.2.val ∧
      endTime (K.wayStart U dep σ.1 σ.2.val) (hK.segLegs dep σ) ≤ K.wayDue U dep σ.1 σ.2.val := by
  refine ⟨isRoute_pathLegs .., ?_, ?_⟩
  · rw [segLegs, wayLegs, finalLoc_pathLegs]
    exact (hK.isWay_way σ.1 (Nat.le_of_lt_succ σ.2.isLt)).2.1
  · rw [segLegs, wayLegs, endTime_pathLegs]
    exact hdep.wayStart_add_pathDur_le σ.1 σ.2.val

/-- The passenger of a way goes on where the way ends, after it is over. -/
theorem wayTo_eq_of_next (hdep : K.IsTimetable U dep) {σ σ' : K.Seg}
    (h : hK.next σ = some σ') : K.wayTo σ.1 σ.2.val = K.wayFrom σ'.1 σ'.2.val ∧
      K.wayDue U dep σ.1 σ.2.val ≤ K.wayStart U dep σ'.1 σ'.2.val := by
  obtain ⟨κ, i, j', hf, hj', hf'⟩ := hK.next_eq_some.mp h
  have hi := K.skel.mem_flights.mp (hK.mem_flights_of_getElem? hf)
  rw [hj']
  simp only [wayTo, wayDue, wayFrom, wayStart, hf, hf', ThreadConfig.orig_succ, true_and]
  exact hdep.thread κ i hi

/-- A way without next way ends in `C_G`. -/
theorem wayTo_eq_cg_of_next_eq_none {σ : K.Seg} (h : hK.next σ = none) :
    K.wayTo σ.1 σ.2.val = .cg := by
  unfold wayTo
  cases hf : (K.block σ.1)[σ.2.val]? with
  | none => rfl
  | some f =>
    obtain ⟨κ, i⟩ := f
    cases i with
    | zero => rfl
    | succ i =>
      exfalso
      have hi := K.skel.mem_flights.mp (hK.mem_flights_of_getElem? hf)
      obtain ⟨k', j', hf'⟩ := hK.exists_getElem? (f := (κ, i)) (K.skel.mem_flights.mpr (by
        dsimp only at hi ⊢
        omega))
      have hj' := (List.getElem?_eq_some_iff.mp hf').1
      rw [next, pequivOfRel_eq_none] at h
      exact h ⟨k', ⟨j' + 1, by omega⟩⟩ ⟨κ, i, j', hf, rfl, hf'⟩

/-- **Every passenger rides a route from `C_I` to `C_G`**: the ways of its track. -/
theorem pax_plan (hdep : K.IsTimetable U dep) (π : Fin (p + r)) :
    ∃ route : List (Leg n (p + r)), route.Perm (paxLegs (K.plan U dep hK.paxAt) π) ∧
      IsRoute .ci 0 route ∧ finalLoc .ci route = .cg := by
  classical
  have hsrc := onTrack_of_source (hK.next_symm_srcSeg π)
  obtain ⟨σ₀, W', hWeq⟩ := List.exists_cons_of_ne_nil (walk_ne_nil hsrc)
  obtain rfl : σ₀ = hK.srcSeg π := by
    have := walk_head? hsrc
    rw [hWeq] at this
    exact Option.some.inj this
  have hchain := walk_isChain hsrc
  rw [hWeq] at hchain
  obtain ⟨hroute, z, hz, hfin⟩ := isRoute_flatMap_of_isChain (hK.segLegs dep)
    (fun σ => K.wayFrom σ.1 σ.2.val) (fun σ => K.wayTo σ.1 σ.2.val)
    (fun σ => K.wayStart U dep σ.1 σ.2.val) (fun σ => K.wayDue U dep σ.1 σ.2.val)
    (hK.segLegs_spec hdep) W' (hK.srcSeg π)
    (hchain.imp fun _ _ h => hK.wayTo_eq_of_next hdep h)
  obtain ⟨z', hz', hnone⟩ := walk_getLast? hsrc
  rw [hWeq, hz] at hz'
  obtain rfl := Option.some.inj hz'
  rw [hK.wayFrom_srcSeg] at hroute hfin
  refine ⟨(walk hK.next (hK.srcSeg π)).flatMap (hK.segLegs dep), ?_,
    by rw [hWeq]; exact hroute.mono (Nat.zero_le _), by
      rw [hWeq, hfin]
      exact hK.wayTo_eq_cg_of_next_eq_none hnone⟩
  -- The legs that carry `π`, plane by plane, are the ways of its track.
  rw [← Multiset.coe_eq_coe]
  have hplane : ∀ k : Fin p, ((K.plan U dep hK.paxAt k).filter fun ℓ => decide (ℓ.pax = some π)) =
      (List.finRange ((K.block k).length + 1)).flatMap fun j =>
        if hK.paxOf ⟨k, j⟩ = some π then hK.segLegs dep ⟨k, j⟩ else [] := by
    intro k
    have := filter_blockLegs_drop (K := K) (U := U) (dep := dep) k (hK.paxAt k) π
      (K.block k).length 0 (by simp) (by simp)
    rw [List.drop_zero] at this
    change (K.blockLegs U dep k (hK.paxAt k) .ci 0 0 (K.block k)).filter _ = _ at this
    rw [plan, this, ← List.range_eq_range', ← List.map_coe_finRange_eq_range, List.flatMap_map]
    refine List.flatMap_congr fun j _ => ?_
    rw [hK.paxAt_val ⟨k, j⟩, segLegs]
  rw [paxLegs, allLegs, List.filter_flatMap, coe_flatMap_finRange]
  simp only [hplane, coe_flatMap_finRange]
  have hmem : ∀ σ : K.Seg, σ ∈ (walk hK.next (hK.srcSeg π)).toFinset ↔ hK.paxOf σ = some π :=
    fun σ => by rw [List.mem_toFinset, mem_walk hsrc, hK.paxOf_eq_some]
  calc ((walk hK.next (hK.srcSeg π)).flatMap (hK.segLegs dep) : Multiset (Leg n (p + r)))
      = ∑ σ ∈ (walk hK.next (hK.srcSeg π)).toFinset,
          (hK.segLegs dep σ : Multiset (Leg n (p + r))) := by
        rw [coe_flatMap_eq_sum_map, List.sum_toFinset _ (walk_nodup hsrc)]
    _ = ∑ σ : K.Seg, if hK.paxOf σ = some π then
          (hK.segLegs dep σ : Multiset (Leg n (p + r))) else 0 := by
        rw [← Finset.sum_filter]
        exact Finset.sum_congr (Finset.ext fun σ => by simp [hmem]) fun _ _ => rfl
    _ = _ := by
        rw [Fintype.sum_sigma]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
        split_ifs <;> rfl

end Valid

/-- **Theorem 4.2(a) of the graph paper (a thread configuration on a flight graph is flown by a
plan).** A valid thread configuration on a flight graph, with a timetable, is flown by a
feasible plan of the graph with `p` planes and `p + r` passengers, whose central landings are
those of the configuration and whose makespan is the latest arrival of the timetable. Nothing
is assumed on the graph: it may be directed, lack any flight, have flights between the hubs and
flights of duration `0`. -/
theorem exists_plan (hK : K.Valid U) (hdep : K.IsTimetable U dep) :
    ∃ P : Plan n (p + r) p, GFeasible U P ∧ planLandings P = K.landings ∧
      planMakespan P = K.arrival U dep :=
  ⟨K.plan U dep hK.paxAt, ⟨hK.gPlaneFeasible_plan hK.paxAt hdep, hK.pax_plan hdep⟩,
    planLandings_plan hK.paxAt, planMakespan_plan hK.paxAt⟩

end GThreadConfig

/-- **Theorem 4.2(a), on points.** Every point (cost, latest arrival) of a valid thread
configuration on a flight graph with a timetable is the point of a feasible plan of the graph
with `p` planes and `p + r` passengers. -/
theorem gThreadPoints_subset_gAchievable (U : FlightGraph n) (c : Fin n → ℕ) :
    gThreadPoints U c p r ⊆ gAchievable U c (p + r) p := by
  rintro _ ⟨K, hK, dep, hdep, rfl⟩
  obtain ⟨P, hP, hland, hmk⟩ := GThreadConfig.exists_plan hK hdep
  exact ⟨P, hP, by rw [planCost_eq_cost_planLandings, hland, hmk, GThreadConfig.cost]⟩

end ZenoFront
