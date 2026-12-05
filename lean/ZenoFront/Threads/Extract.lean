/-
Copyright (c) 2026 Hother. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ZenoFront.Threads.Normal
public import ZenoFront.Threads.Shortest
public import ZenoFront.Threads.OfPlan
public import ZenoFront.Bounds.Guarantees

/-!
# The thread configuration of a normal thread system

A sound thread system whose flown legs are as in `ThreadSys.Flown` gives, under (AΔ), a valid
thread configuration with a timetable (`ThreadSys.OK.exists_threadConfig`): the routes are the
walks of the flown legs, the block of a plane lists the flown legs on its track, and the
departure of a flight is that of its leg. Between two flown legs the plane flies a route, which
lasts at least as long as the way of the configuration (`Network.ATri.hop_add_le_endTime`) and
has its landings (`hopLandings_le_routeLandings`); the city of a connection is the first
landing of that route.

## Main results

* `ZenoFront.exists_route_of_flown`: the destinations of the flown legs of a thread are distinct
  cities followed by `C_I`.
* `ZenoFront.exists_via_of_isRoute`: the ways of one plane.
* `ZenoFront.ThreadSys.OK.exists_threadConfig`: the thread configuration and its timetable.
-/

@[expose] public section

namespace ZenoFront

open Finset

variable {n t p r : ℕ} {ι : Type}

/-! ### The route of a thread -/

/-- The city of a location, if it is one. -/
def Loc.city? : Loc n → Option (Fin n)
  | .city x => some x
  | _ => none

theorem map_city_filterMap : ∀ D : List (Loc n), (∀ d ∈ D, d ≠ .ci ∧ d ≠ .cg) →
    (D.filterMap Loc.city?).map Loc.city = D
  | [], _ => rfl
  | d :: D, h => by
    have ih := map_city_filterMap D fun d' hd' => h d' (List.mem_cons_of_mem _ hd')
    rcases d with _ | x | _
    · exact absurd rfl (h _ List.mem_cons_self).1
    · simp [Loc.city?, ih]
    · exact absurd rfl (h _ List.mem_cons_self).2

/-- **The route of a thread.** Locations that are distinct, none of them `C_G`, the last one
`C_I`, are distinct cities followed by `C_I`. -/
theorem exists_route_of_nodup {D : List (Loc n)} (hnd : (Loc.cg :: D).Nodup)
    (hlast : D.getLast? = some .ci) :
    ∃ R : List (Fin n), R.Nodup ∧ D = R.map Loc.city ++ [.ci] := by
  obtain ⟨D', rfl⟩ : ∃ D', D = D' ++ [.ci] := by
    rcases List.eq_nil_or_concat D with rfl | ⟨D', d, rfl⟩
    · cases hlast
    · rw [List.concat_eq_append, List.getLast?_concat] at hlast
      exact ⟨D', by rw [List.concat_eq_append, Option.some.inj hlast]⟩
  obtain ⟨hcg, hD⟩ := List.nodup_cons.mp hnd
  have hD' : ∀ d ∈ D', d ≠ .ci ∧ d ≠ .cg := fun d hd =>
    ⟨fun e => (List.nodup_append.mp hD).2.2 d hd .ci (by simp) e,
      fun e => hcg (e ▸ List.mem_append_left _ hd)⟩
  refine ⟨D'.filterMap Loc.city?, ?_, by rw [map_city_filterMap D' hD']⟩
  have : ((D'.filterMap Loc.city?).map Loc.city).Nodup := by
    rw [map_city_filterMap D' hD']
    exact (List.nodup_append.mp hD).1
  exact List.Nodup.of_map _ this

/-! ### The ways of one plane -/

/-- The city of the first landing of a route, `z₀` if there is none. -/
def firstCity (z₀ : Fin n) : List (Leg n t) → Fin n
  | [] => z₀
  | ℓ :: _ => ℓ.dst.city?.getD z₀

theorem routeLandings_cons (ℓ : Leg n t) (L : List (Leg n t)) :
    routeLandings (ℓ :: L) = ℓ.dst.cities + routeLandings L := by
  obtain ⟨src, dst, dep, arr, pax⟩ := ℓ
  cases dst <;> simp [routeLandings, Loc.cities]

/-- A route from `C_I` to `C_G` first lands in a city, `firstCity` of the route. -/
theorem exists_cons_of_ci_cg {N : Network n} (z₀ : Fin n) {G : List (Leg n t)} {τ₀ : ℕ}
    (hfl : ∀ ℓ ∈ G, Flies N ℓ) (hr : IsRoute .ci τ₀ G) (hfin : finalLoc .ci G = .cg) :
    ∃ ℓ rest, G = ℓ :: rest ∧ ℓ.dst = .city (firstCity z₀ G) := by
  cases G with
  | nil => cases hfin
  | cons ℓ rest =>
    obtain ⟨y, hy⟩ := (hfl ℓ List.mem_cons_self).dst_city_of_src_isHub (by rw [hr.1]; rfl)
    exact ⟨ℓ, rest, rfl, by simp [firstCity, hy, Loc.city?]⟩

/-- **The ways of one plane.** Let `L` be the rest of the legs of a plane and `G` the legs that
it has flown since its last flown leg, from `a₀` at `τ₀`. If every way is a shortest route there are cities for the
connections such that the plane can fly the flights of the flown legs of `L` at their
departures, is in `C_G` by `M`, and lands, in the configuration, among the landings of `G` and
`L`. The flight of a flown leg `f` is `fid f`. -/
theorem exists_via_of_isRoute {N : Network n} (hA : N.WayShortest) (route : Fin r → List (Fin n))
    (block : Fin p → List (Fin r × ℕ)) (k : Fin p) (leg : ι → Leg n t)
    (fid : ι → Option (Fin r × ℕ)) (dep : Fin r × ℕ → ℕ) (z₀ : Fin n) (M : ℕ)
    (hfid : ∀ (v : Fin p → ℕ → Fin n) (f : ι) (id : Fin r × ℕ), fid f = some id →
      (⟨route, block, v⟩ : ThreadConfig n p r).orig id = (leg f).src ∧
      (⟨route, block, v⟩ : ThreadConfig n p r).dest id = (leg f).dst ∧
      dep id = (leg f).dep ∧
      dep id + (⟨route, block, v⟩ : ThreadConfig n p r).len N id = (leg f).arr ∧
      (leg f).src ≠ .ci ∧ (leg f).dst ≠ .cg) :
    ∀ (L : List ι) (G : List (Leg n t)) (a₀ : Loc n) (τ₀ : ℕ), a₀ ≠ .cg →
      (∀ ℓ ∈ G ++ L.map leg, Flies N ℓ) → IsRoute a₀ τ₀ (G ++ L.map leg) →
      finalLoc a₀ (G ++ L.map leg) = .cg → endTime τ₀ (G ++ L.map leg) ≤ M →
      ∃ w : ℕ → Fin n, ∀ (v : Fin p → ℕ → Fin n) (j : ℕ), (∀ i, v k (j + i) = w i) →
        (⟨route, block, v⟩ : ThreadConfig n p r).BlockOK N dep k a₀ τ₀ j (L.filterMap fid) ∧
        (⟨route, block, v⟩ : ThreadConfig n p r).blockArr N dep k a₀ τ₀ j
          (L.filterMap fid) ≤ M ∧
        (⟨route, block, v⟩ : ThreadConfig n p r).blockLandings k a₀ j (L.filterMap fid) ≤
          routeLandings (G ++ L.map leg)
  | [], G, a₀, τ₀, ha₀, hfl, hr, hfin, hM => by
    simp only [List.map_nil, List.append_nil] at hfl hr hfin hM ⊢
    refine ⟨fun _ => firstCity z₀ G, fun v j hv => ?_⟩
    have hvj : v k j = firstCity z₀ G := hv 0
    have hz : a₀ = .ci → (Loc.cg : Loc n) = .cg → ∃ (ℓ : Leg n t) (rest : List (Leg n t)),
        G = ℓ :: rest ∧ ℓ.dst = .city (firstCity z₀ G) := fun e _ => by
      subst e
      exact exists_cons_of_ci_cg z₀ hfl hr hfin
    refine ⟨trivial, ?_, ?_⟩
    · change τ₀ + N.hop (v k j) a₀ .cg ≤ M
      rw [hvj]
      exact (hA _ _ _ _ _ _ hfl hr hfin ha₀ (by simp) hz).trans hM
    · change hopLandings (v k j) a₀ .cg ≤ routeLandings G
      rw [hvj]
      exact hopLandings_le_routeLandings hfin _ hz
  | f :: L, G, a₀, τ₀, ha₀, hfl, hr, hfin, hM => by
    cases hf : fid f with
    | none =>
      have e : G ++ (f :: L).map leg = (G ++ [leg f]) ++ L.map leg := by simp
      rw [e] at hfl hr hfin hM ⊢
      rw [List.filterMap_cons_none hf]
      exact exists_via_of_isRoute hA route block k leg fid dep z₀ M hfid L (G ++ [leg f]) a₀ τ₀
        ha₀ hfl hr hfin hM
    | some id =>
      rw [List.map_cons] at hfl hr hfin hM ⊢
      rw [isRoute_append] at hr
      obtain ⟨hrG, hsrc, htime, hrL⟩ := hr
      rw [finalLoc_append, finalLoc_cons] at hfin
      rw [endTime_append, endTime_cons] at hM
      have hflG : ∀ ℓ ∈ G, Flies N ℓ := fun ℓ hℓ => hfl ℓ (List.mem_append_left _ hℓ)
      have hflL : ∀ ℓ ∈ [] ++ L.map leg, Flies N ℓ := fun ℓ hℓ =>
        hfl ℓ (List.mem_append_right _ (List.mem_cons_of_mem _ (by simpa using hℓ)))
      obtain ⟨-, -, -, -, hsci, hdcg⟩ := hfid (fun _ _ => z₀) f id hf
      obtain ⟨w', hw'⟩ := exists_via_of_isRoute hA route block k leg fid dep z₀ M hfid L []
        (leg f).dst (leg f).arr hdcg hflL (by simpa using hrL) (by simpa using hfin)
        (by simpa using hM)
      refine ⟨fun i => match i with
        | 0 => firstCity z₀ G
        | i + 1 => w' i, fun v j hv => ?_⟩
      obtain ⟨horig, hdest, hdep, harr, -, -⟩ := hfid v f id hf
      have hvj : v k j = firstCity z₀ G := hv 0
      obtain ⟨ih₁, ih₂, ih₃⟩ := hw' v (j + 1) fun i => by
        have := hv (i + 1)
        rwa [← Nat.add_assoc, Nat.add_right_comm] at this
      have hz : a₀ = .ci → (leg f).src = .cg → ∃ (ℓ : Leg n t) (rest : List (Leg n t)),
          G = ℓ :: rest ∧ ℓ.dst = .city (firstCity z₀ G) := fun e e' => by
        subst e
        exact exists_cons_of_ci_cg z₀ hflG hrG (hsrc.symm.trans e')
      rw [List.filterMap_cons_some hf]
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
      · rw [horig, hdep]
        change τ₀ + N.hop (v k j) a₀ (leg f).src ≤ _
        rw [hvj]
        exact (hA _ _ _ _ _ _ hflG hrG hsrc.symm ha₀ hsci hz).trans htime
      · rw [hdest, harr]
        exact ih₁
      · change (⟨route, block, v⟩ : ThreadConfig n p r).blockArr N dep k
          ((⟨route, block, v⟩ : ThreadConfig n p r).dest id)
          (dep id + (⟨route, block, v⟩ : ThreadConfig n p r).len N id) (j + 1) _ ≤ M
        rw [hdest, harr]
        exact ih₂
      · change hopLandings (v k j) a₀ ((⟨route, block, v⟩ : ThreadConfig n p r).orig id) +
          ((⟨route, block, v⟩ : ThreadConfig n p r).dest id).cities +
          (⟨route, block, v⟩ : ThreadConfig n p r).blockLandings k
            ((⟨route, block, v⟩ : ThreadConfig n p r).dest id) (j + 1) _ ≤ _
        rw [horig, hdest, hvj, routeLandings_append, routeLandings_cons, add_assoc]
        exact add_le_add (hopLandings_le_routeLandings hsrc.symm _ hz)
          (add_le_add le_rfl (by simpa using ih₃))

/-! ### The configuration -/

/-- The destination of the `i`-th flight of a route, read on the list of its locations. -/
theorem dest_eq_of_getElem? (R : List (Fin n)) {i : ℕ} {d : Loc n}
    (h : (R.map Loc.city ++ [.ci])[i]? = some d) :
    (match R[i]? with
      | some x => Loc.city x
      | none => Loc.ci) = d := by
  have hlenmap : (R.map Loc.city).length = R.length := List.length_map _
  rcases Nat.lt_or_ge i R.length with hi | hi
  · rw [List.getElem?_append_left (by omega), List.getElem?_map,
      List.getElem?_eq_getElem hi] at h
    rw [List.getElem?_eq_getElem hi]
    exact Option.some.inj h
  · rw [List.getElem?_append_right (by omega), hlenmap] at h
    rw [List.getElem?_eq_none hi]
    have hi' : i - R.length = 0 := by
      by_contra hne
      rw [List.getElem?_eq_none (by simp only [List.length_singleton]; omega)] at h
      cases h
    rw [hi'] at h
    exact Option.some.inj h

namespace ThreadSys

variable {S : ThreadSys n t p r ι} {N : Network n} {M : ℕ} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
/-- A live leg of a sound thread system on the flight graph of a network is a flight of the
network. -/
theorem OK.flies_network (h : S.OK N.toGraph M) {i : ι} (hi : i ∈ S.live) :
    Flies N (S.leg i) :=
  h.flies i hi

/-- The landings of the live legs are those of the tracks of the planes. -/
theorem OK.landings_eq_sum_track {U : FlightGraph n} (h : S.OK U M) :
    S.landings = ∑ k, routeLandings ((S.track k).map S.leg) := by
  have hlive : S.live = univ.biUnion fun k => (S.track k).toFinset := by
    ext i
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, List.mem_toFinset]
    exact ⟨fun hi => h.exists_mem_track hi, fun ⟨k, hk⟩ => h.live_of_mem_track hk⟩
  rw [landings, hlive, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [List.sum_toFinset _ (h.track_nodup k), routeLandings_eq_sum_map, List.map_map]
    rfl
  · intro k _ k' _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro i hi hi'
    exact hne (h.track_inj (List.mem_toFinset.mp hi) (List.mem_toFinset.mp hi'))

/-- **The thread configuration of a normal thread system.** If every way is a shortest route
(`Network.WayShortest`, which (AΔ) implies), a sound thread system
whose flown legs form, for every thread, a walk from `C_G` to `C_I` through distinct locations,
each leg leaving no later than the previous one arrives, gives a valid thread configuration
with a timetable, whose planes are in `C_G` by `M` and whose landings are among those of the
live legs. -/
theorem OK.exists_threadConfig (hA : N.WayShortest) (h : S.OK N.toGraph M) {F : Fin r → List ι}
    (hF : S.Flown F) :
    ∃ K : ThreadConfig n p r, K.Valid ∧ ∃ dep, K.IsTimetable N dep ∧
      K.arrival N dep ≤ M ∧ K.landings ≤ S.landings := by
  classical
  -- the routes
  have hroute : ∀ κ, ∃ R : List (Fin n), R.Nodup ∧
      (F κ).map (fun f => (S.leg f).dst) = R.map Loc.city ++ [.ci] := fun κ => by
    obtain ⟨f, hf, hfd⟩ := hF.last κ
    exact exists_route_of_nodup (hF.nodup_dst κ) (by rw [List.getLast?_map, hf, Option.map_some,
      hfd])
  choose R hRnd hR using hroute
  have hlen : ∀ κ, (F κ).length = (R κ).length + 1 := fun κ => by
    simpa using congrArg List.length (hR κ)
  -- the flight of a flown leg
  set fid : ι → Option (Fin r × ℕ) := fun f =>
    if hf : ∃ id : Fin r × ℕ, (F id.1)[id.2]? = some f then some hf.choose else none with hfid_def
  have hfid : ∀ f id, fid f = some id ↔ (F id.1)[id.2]? = some f := fun f id => by
    constructor
    · intro hf
      simp only [hfid_def] at hf
      split_ifs at hf with hex
      rw [← Option.some.inj hf]
      exact hex.choose_spec
    · intro hf
      have hex : ∃ id : Fin r × ℕ, (F id.1)[id.2]? = some f := ⟨id, hf⟩
      simp only [hfid_def, hex, ↓reduceDIte]
      obtain ⟨h₁, h₂⟩ := getElem?_inj_of_nodup_flatMap hF.nodup hex.choose_spec hf
      rw [Prod.ext h₁ h₂]
  set dep : Fin r × ℕ → ℕ := fun id =>
    match (F id.1)[id.2]? with
    | some f => (S.leg f).dep
    | none => 0 with hdep_def
  set block : Fin p → List (Fin r × ℕ) := fun k => (S.track k).filterMap fid with hblock
  -- the flights are the flown legs
  have hflight : ∀ (v : Fin p → ℕ → Fin n) (f : ι) (id : Fin r × ℕ), fid f = some id →
      (⟨R, block, v⟩ : ThreadConfig n p r).orig id = (S.leg f).src ∧
      (⟨R, block, v⟩ : ThreadConfig n p r).dest id = (S.leg f).dst ∧
      dep id = (S.leg f).dep ∧
      dep id + (⟨R, block, v⟩ : ThreadConfig n p r).len N id = (S.leg f).arr ∧
      (S.leg f).src ≠ .ci ∧ (S.leg f).dst ≠ .cg := by
    intro v f id hf
    obtain ⟨κ, i⟩ := id
    have hget : (F κ)[i]? = some f := (hfid f (κ, i)).mp hf
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hget
    have hdest : ∀ j (hj : j < (F κ).length),
        (⟨R, block, v⟩ : ThreadConfig n p r).dest (κ, j) = (S.leg (F κ)[j]).dst := fun j hj => by
      refine dest_eq_of_getElem? (R κ) ?_
      rw [← hR κ, List.getElem?_map, List.getElem?_eq_getElem hj]
      rfl
    have horig : (⟨R, block, v⟩ : ThreadConfig n p r).orig (κ, i) = (S.leg (F κ)[i]).src := by
      cases i with
      | zero =>
        obtain ⟨f₀, hf₀, hsrc⟩ := hF.head κ
        rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hi] at hf₀
        rw [Option.some.inj hf₀, hsrc]
        rfl
      | succ i =>
        rw [ThreadConfig.orig_succ, hdest i (by omega)]
        exact ((hF.chain κ).getElem i hi).1
    have hsci : (S.leg (F κ)[i]).src ≠ .ci := by
      rw [← horig]
      exact ThreadConfig.orig_ne_ci _
        ((ThreadConfig.mem_flights _).mpr (by have := hlen κ; dsimp only; omega))
    have hdcg : (S.leg (F κ)[i]).dst ≠ .cg := by
      rw [← hdest i hi]
      exact ThreadConfig.dest_ne_cg _ _
    obtain ⟨τ, hτ, harr⟩ := h.flies_network (hF.live κ _ (List.getElem_mem hi))
    refine ⟨horig, hdest i hi, by simp [hdep_def, hget], ?_, hsci, hdcg⟩
    have hdep : dep (κ, i) = (S.leg (F κ)[i]).dep := by simp [hdep_def, hget]
    rw [hdep, ThreadConfig.len, horig, hdest i hi, hτ, harr]
    rfl
  -- the ways of every plane
  have hplane : ∀ k, ∃ w : ℕ → Fin n, ∀ (v : Fin p → ℕ → Fin n), (∀ i, v k i = w i) →
      (⟨R, block, v⟩ : ThreadConfig n p r).BlockOK N dep k .ci 0 0 (block k) ∧
      (⟨R, block, v⟩ : ThreadConfig n p r).blockArr N dep k .ci 0 0 (block k) ≤ M ∧
      (⟨R, block, v⟩ : ThreadConfig n p r).blockLandings k .ci 0 (block k) ≤
        routeLandings ((S.track k).map S.leg) := by
    intro k
    have hstart : S.start k ∈ S.track k := (mem_walk (h.onTrack_start k)).mpr .refl
    obtain ⟨z₀, -⟩ := (h.flies_network (h.start_live k)).dst_city_of_src_isHub
      (by rw [h.start_ci k]; rfl)
    obtain ⟨w, hw⟩ := exists_via_of_isRoute hA R block k S.leg fid dep z₀ M hflight
      (S.track k) [] .ci 0 (by simp) (fun ℓ hℓ => h.flies_of_mem_track (by simpa using hℓ))
      (by simpa using h.isRoute_track k) (by simpa using h.finalLoc_track k)
      (by
        rw [List.nil_append]
        refine endTime_le_of_forall_arr_le _ 0 (Nat.zero_le _) fun ℓ hℓ => ?_
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hℓ
        exact h.bound i (h.live_of_mem_track hi))
    exact ⟨w, fun v hv => by simpa using hw v 0 (by simpa using hv)⟩
  choose w hw using hplane
  -- the flights of the blocks
  have hmem : ∀ id : Fin r × ℕ, id ∈ (List.finRange p).flatMap block ↔
      id.2 ≤ (R id.1).length := by
    intro id
    simp only [List.mem_flatMap, List.mem_finRange, true_and, hblock, List.mem_filterMap]
    constructor
    · rintro ⟨k, f, -, hf⟩
      have := (List.getElem?_eq_some_iff.mp ((hfid f id).mp hf)).1
      have := hlen id.1
      omega
    · intro hid
      have hi : id.2 < (F id.1).length := by have := hlen id.1; omega
      obtain ⟨k, hk⟩ := h.exists_mem_track (hF.live id.1 _ (List.getElem_mem hi))
      exact ⟨k, _, hk, (hfid _ id).mpr (List.getElem?_eq_getElem hi)⟩
  have hfidinj : ∀ f f' id, fid f = some id → fid f' = some id → f = f' := fun f f' id hf hf' =>
    Option.some.inj (((hfid f id).mp hf).symm.trans ((hfid f' id).mp hf'))
  have hnodup : ((List.finRange p).flatMap block).Nodup := by
    refine List.nodup_flatMap.mpr ⟨fun k _ => ?_, ?_⟩
    · exact (h.track_nodup k).filterMap fun f f' id hf hf' => hfidinj f f' id hf hf'
    · refine (List.nodup_finRange p).pairwise_of_forall_ne fun k _ k' _ hne => ?_
      intro id hid hid'
      obtain ⟨f, hf, hfid₁⟩ := List.mem_filterMap.mp hid
      obtain ⟨f', hf', hfid₂⟩ := List.mem_filterMap.mp hid'
      obtain rfl := hfidinj f f' id hfid₁ hfid₂
      exact hne (h.track_inj hf hf')
  refine ⟨⟨R, block, w⟩, ⟨fun κ hnil => ?_, hRnd, ?_⟩, dep, ⟨fun k => (hw k w fun _ => rfl).1,
    fun κ i hi => ?_⟩, Finset.sup_le fun k _ => (hw k w fun _ => rfl).2.1, ?_⟩
  · -- a route has a city: there is no flight between the hubs
    have h0 : 0 < (F κ).length := by have := hlen κ; omega
    obtain ⟨horig, hdest, -, -, -, -⟩ := hflight w _ (κ, 0)
      ((hfid _ (κ, 0)).mpr (List.getElem?_eq_getElem h0))
    obtain ⟨τ, hτ, -⟩ := h.flies_network (hF.live κ _ (List.getElem_mem h0))
    have hnil' : R κ = [] := hnil
    rw [← horig, ← hdest] at hτ
    simp [ThreadConfig.dest, ThreadConfig.orig, hnil', Network.duration] at hτ
  · refine (List.perm_ext_iff_of_nodup hnodup (ThreadConfig.nodup_flights _)).mpr fun id => ?_
    rw [hmem id, ThreadConfig.mem_flights]
  · -- no thread waits forward
    have hi₀ : i < (R κ).length := hi
    have hi' : i + 1 < (F κ).length := by have := hlen κ; omega
    obtain ⟨-, -, hdep₁, harr₁, -, -⟩ := hflight w _ (κ, i)
      ((hfid _ (κ, i)).mpr (List.getElem?_eq_getElem (Nat.lt_of_succ_lt hi')))
    obtain ⟨-, -, hdep₂, -, -, -⟩ := hflight w _ (κ, i + 1)
      ((hfid _ (κ, i + 1)).mpr (List.getElem?_eq_getElem hi'))
    rw [hdep₂, harr₁]
    exact ((hF.chain κ).getElem i hi').2
  · rw [h.landings_eq_sum_track]
    exact Finset.sum_le_sum fun k _ => (hw k w fun _ => rfl).2.2

end ThreadSys

end ZenoFront
