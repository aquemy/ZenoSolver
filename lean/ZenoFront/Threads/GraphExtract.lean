/-
Copyright (c) 2026 Hother. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ZenoFront.Threads.Extract
public import ZenoFront.Threads.GraphPax

/-!
# The thread configuration on a flight graph of a normal thread system

A sound thread system on a flight graph whose flown legs are as in `ThreadSys.Flown` gives a
valid thread configuration on the graph with a timetable (`ThreadSys.OK.exists_gThreadConfig`):
the routes are the walks of the flown legs, the block of a plane lists the flown legs on its
track, and the departure of a flight is that of its leg. Between two flown legs the plane flies a
route of flights; the way of the configuration is that route without its closed parts
(`exists_isWay_of_isRoute`): a simple path of the graph with the same ends that lasts no longer
and lands among the landings of the route.

This is the last step of the proof of Theorem 5.24(b), where the clique replaces the route of
the plane by a direct flight and needs the triangle inequality for it (`Extract.lean`). Here the
plane keeps its own walk, and no hypothesis on the durations is used.

## Main results

* `ZenoFront.exists_isWay_of_isRoute`: a route of flights contains a simple path with the same
  ends, no later, whose landings are among its own.
* `ZenoFront.exists_ways_of_isRoute`: the ways of one plane.
* `ZenoFront.ThreadSys.OK.exists_gThreadConfig`: the thread configuration and its timetable.
-/

@[expose] public section

namespace ZenoFront

open Finset

variable {n t p r : ℕ} {ι : Type}

/-! ### A route contains a simple path -/

/-- The end of a walk is a walk. -/
theorem FlightGraph.IsWalk.of_append {U : FlightGraph n} : ∀ (pre : List (Loc n)) (x a : Loc n)
    (suf : List (Loc n)), U.IsWalk x (pre ++ a :: suf) → U.IsWalk a suf
  | [], _, _, _, h => h.2
  | _ :: pre, _, a, suf, h => FlightGraph.IsWalk.of_append pre _ a suf h.2

theorem walkEnd_append : ∀ (pre : List (Loc n)) (x a : Loc n) (suf : List (Loc n)),
    walkEnd x (pre ++ a :: suf) = walkEnd a suf
  | [], _, _, _ => rfl
  | y :: pre, _, a, suf => walkEnd_append pre y a suf

/-- The end of a walk lasts no longer than the walk. -/
theorem pathDur_le_append (U : FlightGraph n) : ∀ (pre : List (Loc n)) (x a : Loc n)
    (suf : List (Loc n)), pathDur U (a :: suf) ≤ pathDur U (x :: (pre ++ a :: suf))
  | [], x, a, suf => by
    rw [List.nil_append, pathDur_cons_cons]
    omega
  | y :: pre, x, a, suf => by
    have := pathDur_le_append U pre y a suf
    rw [List.cons_append, pathDur_cons_cons]
    omega

theorem wayCities_append (w w' : List (Loc n)) :
    wayCities (w ++ w') = wayCities w + wayCities w' := by
  simp [wayCities]

/-- **A route of flights contains a simple path with the same ends.** A route from `a` at `τ`
made of flights of `U` gives a way of `U` from `a` to the end of the route (a walk through
distinct locations) that, started at `τ`, is over when the route ends, and whose central
landings are among those of the route: the closed parts of the route are removed. Nothing is
assumed on the durations. -/
theorem exists_isWay_of_isRoute {U : FlightGraph n} : ∀ (G : List (Leg n t)) (a : Loc n) (τ : ℕ),
    (∀ ℓ ∈ G, GFlies U ℓ) → IsRoute a τ G →
    ∃ w : List (Loc n), U.IsWay a w (finalLoc a G) ∧ τ + pathDur U (a :: w) ≤ endTime τ G ∧
      wayCities w ≤ routeLandings G
  | [], a, τ, _, _ => ⟨[], ⟨trivial, rfl, by simp⟩, by simp [endTime], by simp [routeLandings]⟩
  | ℓ :: G, a, τ, hfl, hr => by
    obtain ⟨hsrc, hτ, hr'⟩ := hr
    obtain ⟨δ, hδ, harr⟩ := hfl ℓ List.mem_cons_self
    obtain ⟨w', ⟨hw, hend, hnd⟩, htime, hland⟩ := exists_isWay_of_isRoute G ℓ.dst ℓ.arr
      (fun m hm => hfl m (List.mem_cons_of_mem _ hm)) hr'
    rw [finalLoc_cons, endTime_cons, routeLandings_cons]
    by_cases hmem : a ∈ ℓ.dst :: w'
    · -- the route comes back to `a`: the way starts after its last visit
      obtain ⟨pre, suf, hsplit⟩ := List.append_of_mem hmem
      rcases pre with _ | ⟨y, pre⟩
      · obtain ⟨rfl, rfl⟩ := List.cons.inj hsplit
        exact ⟨w', ⟨hw, hend, hnd⟩, by omega, hland.trans le_add_self⟩
      · rw [List.cons_append] at hsplit
        obtain ⟨rfl, rfl⟩ := List.cons.inj hsplit
        have hd := pathDur_le_append U pre ℓ.dst a suf
        refine ⟨suf, ⟨hw.of_append pre _ a suf, (walkEnd_append pre _ a suf).symm.trans hend,
          (List.nodup_cons.mp hnd).2.of_append_right⟩, by omega, ?_⟩
        rw [wayCities_append, wayCities_cons] at hland
        exact (le_add_self.trans le_add_self).trans (hland.trans le_add_self)
    · refine ⟨ℓ.dst :: w', ⟨⟨?_, hw⟩, hend, List.nodup_cons.mpr ⟨hmem, hnd⟩⟩, ?_, ?_⟩
      · rw [← hsrc, hδ]
        rfl
      · rw [pathDur_cons_cons, ← hsrc, hδ, Option.getD_some]
        omega
      · rw [wayCities_cons]
        exact add_le_add le_rfl hland

/-! ### The ways of one plane -/

/-- **The ways of one plane.** Let `L` be the rest of the legs of a plane and `G` the legs that
it has flown since its last flown leg, from `a₀` at `τ₀`. There are ways, simple paths of the
graph, such that the plane can fly the flights of the flown legs of `L` at their departures, is
in `C_G` by `M`, and lands, in the configuration, among the landings of `G` and `L`. The flight
of a flown leg `f` is `fid f`. -/
theorem exists_ways_of_isRoute {U : FlightGraph n} (route : Fin r → List (Fin n))
    (block : Fin p → List (Fin r × ℕ)) (k : Fin p) (leg : ι → Leg n t)
    (fid : ι → Option (Fin r × ℕ)) (dep : Fin r × ℕ → ℕ) (M : ℕ)
    (hfid : ∀ (v : Fin p → ℕ → List (Loc n)) (f : ι) (id : Fin r × ℕ), fid f = some id →
      (⟨route, block, v⟩ : GThreadConfig n p r).orig id = (leg f).src ∧
      (⟨route, block, v⟩ : GThreadConfig n p r).dest id = (leg f).dst ∧
      dep id = (leg f).dep ∧
      dep id + (⟨route, block, v⟩ : GThreadConfig n p r).len U id = (leg f).arr) :
    ∀ (L : List ι) (G : List (Leg n t)) (a₀ : Loc n) (τ₀ : ℕ),
      (∀ ℓ ∈ G ++ L.map leg, GFlies U ℓ) → IsRoute a₀ τ₀ (G ++ L.map leg) →
      finalLoc a₀ (G ++ L.map leg) = .cg → endTime τ₀ (G ++ L.map leg) ≤ M →
      ∃ w : ℕ → List (Loc n), ∀ (v : Fin p → ℕ → List (Loc n)) (j : ℕ),
        (∀ i, v k (j + i) = w i) →
        (⟨route, block, v⟩ : GThreadConfig n p r).WaysOK U k a₀ j (L.filterMap fid) ∧
        (⟨route, block, v⟩ : GThreadConfig n p r).BlockOK U dep k a₀ τ₀ j (L.filterMap fid) ∧
        (⟨route, block, v⟩ : GThreadConfig n p r).blockArr U dep k a₀ τ₀ j
          (L.filterMap fid) ≤ M ∧
        (⟨route, block, v⟩ : GThreadConfig n p r).blockLandings k j (L.filterMap fid) ≤
          routeLandings (G ++ L.map leg)
  | [], G, a₀, τ₀, hfl, hr, hfin, hM => by
    simp only [List.map_nil, List.append_nil] at hfl hr hfin hM ⊢
    obtain ⟨w₀, hway, hdur, hland⟩ := exists_isWay_of_isRoute G a₀ τ₀ hfl hr
    refine ⟨fun _ => w₀, fun v j hv => ?_⟩
    have hvj : v k j = w₀ := hv 0
    refine ⟨?_, trivial, ?_, ?_⟩
    · change U.IsWay a₀ (v k j) .cg
      rw [hvj, ← hfin]
      exact hway
    · change τ₀ + pathDur U (a₀ :: v k j) ≤ M
      rw [hvj]
      exact hdur.trans hM
    · change wayCities (v k j) ≤ routeLandings G
      rw [hvj]
      exact hland
  | f :: L, G, a₀, τ₀, hfl, hr, hfin, hM => by
    cases hf : fid f with
    | none =>
      have e : G ++ (f :: L).map leg = (G ++ [leg f]) ++ L.map leg := by simp
      rw [e] at hfl hr hfin hM ⊢
      rw [List.filterMap_cons_none hf]
      exact exists_ways_of_isRoute route block k leg fid dep M hfid L (G ++ [leg f]) a₀ τ₀
        hfl hr hfin hM
    | some id =>
      rw [List.map_cons] at hfl hr hfin hM ⊢
      rw [isRoute_append] at hr
      obtain ⟨hrG, hsrc, htime, hrL⟩ := hr
      rw [finalLoc_append, finalLoc_cons] at hfin
      rw [endTime_append, endTime_cons] at hM
      have hflG : ∀ ℓ ∈ G, GFlies U ℓ := fun ℓ hℓ => hfl ℓ (List.mem_append_left _ hℓ)
      have hflL : ∀ ℓ ∈ [] ++ L.map leg, GFlies U ℓ := fun ℓ hℓ =>
        hfl ℓ (List.mem_append_right _ (List.mem_cons_of_mem _ (by simpa using hℓ)))
      obtain ⟨w₀, hway, hdur, hland⟩ := exists_isWay_of_isRoute G a₀ τ₀ hflG hrG
      obtain ⟨w', hw'⟩ := exists_ways_of_isRoute route block k leg fid dep M hfid L []
        (leg f).dst (leg f).arr hflL (by simpa using hrL) (by simpa using hfin)
        (by simpa using hM)
      refine ⟨fun i => match i with
        | 0 => w₀
        | i + 1 => w' i, fun v j hv => ?_⟩
      obtain ⟨horig, hdest, hdep, harr⟩ := hfid v f id hf
      have hvj : v k j = w₀ := hv 0
      obtain ⟨ih₀, ih₁, ih₂, ih₃⟩ := hw' v (j + 1) fun i => by
        have := hv (i + 1)
        rwa [← Nat.add_assoc, Nat.add_right_comm] at this
      rw [List.filterMap_cons_some hf]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
      · change U.IsWay a₀ (v k j) ((⟨route, block, v⟩ : GThreadConfig n p r).orig id)
        rw [hvj, horig, hsrc]
        exact hway
      · rw [hdest]
        exact ih₀
      · change τ₀ + pathDur U (a₀ :: v k j) ≤ dep id
        rw [hvj, hdep]
        exact hdur.trans htime
      · rw [hdest, harr]
        exact ih₁
      · change (⟨route, block, v⟩ : GThreadConfig n p r).blockArr U dep k
          ((⟨route, block, v⟩ : GThreadConfig n p r).dest id)
          (dep id + (⟨route, block, v⟩ : GThreadConfig n p r).len U id) (j + 1) _ ≤ M
        rw [hdest, harr]
        exact ih₂
      · change wayCities (v k j) + ((⟨route, block, v⟩ : GThreadConfig n p r).dest id).cities +
          (⟨route, block, v⟩ : GThreadConfig n p r).blockLandings k (j + 1) _ ≤ _
        rw [hdest, hvj, routeLandings_append, routeLandings_cons, add_assoc]
        exact add_le_add hland (add_le_add le_rfl (by simpa using ih₃))

/-! ### The configuration -/

namespace ThreadSys

variable {S : ThreadSys n t p r ι} {U : FlightGraph n} {M : ℕ} [Fintype ι] [DecidableEq ι]

/-- **The thread configuration on a flight graph of a normal thread system.** A sound thread
system on a flight graph whose flown legs form, for every thread, a walk from `C_G` to `C_I`
through distinct locations, each leg leaving no later than the previous one arrives, gives a
thread configuration that is valid on the graph, with a timetable, whose planes are in `C_G` by
`M` and whose landings are among those of the live legs. No hypothesis on the durations is
used. -/
theorem OK.exists_gThreadConfig (h : S.OK U M) {F : Fin r → List ι} (hF : S.Flown F) :
    ∃ K : GThreadConfig n p r, K.Valid U ∧ ∃ dep, K.IsTimetable U dep ∧
      K.arrival U dep ≤ M ∧ K.landings ≤ S.landings := by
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
  have hflight : ∀ (v : Fin p → ℕ → List (Loc n)) (f : ι) (id : Fin r × ℕ), fid f = some id →
      (⟨R, block, v⟩ : GThreadConfig n p r).orig id = (S.leg f).src ∧
      (⟨R, block, v⟩ : GThreadConfig n p r).dest id = (S.leg f).dst ∧
      dep id = (S.leg f).dep ∧
      dep id + (⟨R, block, v⟩ : GThreadConfig n p r).len U id = (S.leg f).arr := by
    intro v f id hf
    obtain ⟨κ, i⟩ := id
    have hget : (F κ)[i]? = some f := (hfid f (κ, i)).mp hf
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hget
    have hdest : ∀ j (hj : j < (F κ).length),
        (⟨R, block, v⟩ : GThreadConfig n p r).dest (κ, j) = (S.leg (F κ)[j]).dst := fun j hj => by
      refine dest_eq_of_getElem? (R κ) ?_
      rw [← hR κ, List.getElem?_map, List.getElem?_eq_getElem hj]
      rfl
    have horig : (⟨R, block, v⟩ : GThreadConfig n p r).orig (κ, i) = (S.leg (F κ)[i]).src := by
      cases i with
      | zero =>
        obtain ⟨f₀, hf₀, hsrc⟩ := hF.head κ
        rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hi] at hf₀
        rw [Option.some.inj hf₀, hsrc]
        rfl
      | succ i =>
        change (⟨R, block, v⟩ : GThreadConfig n p r).dest (κ, i) = _
        rw [hdest i (by omega)]
        exact ((hF.chain κ).getElem i hi).1
    obtain ⟨τ, hτ, harr⟩ := h.flies _ (hF.live κ _ (List.getElem_mem hi))
    refine ⟨horig, hdest i hi, by simp [hdep_def, hget], ?_⟩
    have hdep : dep (κ, i) = (S.leg (F κ)[i]).dep := by simp [hdep_def, hget]
    rw [hdep, GThreadConfig.len, horig, hdest i hi, hτ, harr]
    rfl
  -- the ways of every plane
  have hplane : ∀ k, ∃ w : ℕ → List (Loc n), ∀ (v : Fin p → ℕ → List (Loc n)),
      (∀ i, v k i = w i) →
      (⟨R, block, v⟩ : GThreadConfig n p r).WaysOK U k .ci 0 (block k) ∧
      (⟨R, block, v⟩ : GThreadConfig n p r).BlockOK U dep k .ci 0 0 (block k) ∧
      (⟨R, block, v⟩ : GThreadConfig n p r).blockArr U dep k .ci 0 0 (block k) ≤ M ∧
      (⟨R, block, v⟩ : GThreadConfig n p r).blockLandings k 0 (block k) ≤
        routeLandings ((S.track k).map S.leg) := by
    intro k
    obtain ⟨w, hw⟩ := exists_ways_of_isRoute R block k S.leg fid dep M hflight
      (S.track k) [] .ci 0 (fun ℓ hℓ => h.flies_of_mem_track (by simpa using hℓ))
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
  refine ⟨⟨R, block, w⟩, ⟨hRnd, fun id hid => ?_, ?_, fun k => (hw k w fun _ => rfl).1⟩, dep,
    ⟨fun k => (hw k w fun _ => rfl).2.1, fun κ i hi => ?_⟩,
    Finset.sup_le fun k _ => (hw k w fun _ => rfl).2.2.1, ?_⟩
  · -- a flight of a route is a flown leg, which is a flight of the graph
    have hid' : id.2 ≤ (R id.1).length := (GThreadConfig.skel ⟨R, block, w⟩).mem_flights.mp hid
    have hi : id.2 < (F id.1).length := by have := hlen id.1; omega
    obtain ⟨horig, hdest, -, -⟩ := hflight w _ id ((hfid _ id).mpr (List.getElem?_eq_getElem hi))
    obtain ⟨τ, hτ, -⟩ := h.flies _ (hF.live id.1 _ (List.getElem_mem hi))
    rw [horig, hdest, hτ]
    rfl
  · refine (List.perm_ext_iff_of_nodup hnodup (ThreadConfig.nodup_flights _)).mpr fun id => ?_
    rw [hmem id]
    exact (GThreadConfig.skel ⟨R, block, w⟩).mem_flights.symm
  · -- no thread waits forward
    have hi₀ : i < (R κ).length := hi
    have hi' : i + 1 < (F κ).length := by have := hlen κ; omega
    obtain ⟨-, -, hdep₁, harr₁⟩ := hflight w _ (κ, i)
      ((hfid _ (κ, i)).mpr (List.getElem?_eq_getElem (Nat.lt_of_succ_lt hi')))
    obtain ⟨-, -, hdep₂, -⟩ := hflight w _ (κ, i + 1)
      ((hfid _ (κ, i + 1)).mpr (List.getElem?_eq_getElem hi'))
    rw [hdep₂, harr₁]
    exact ((hF.chain κ).getElem i hi').2
  · rw [h.landings_eq_sum_track]
    exact Finset.sum_le_sum fun k _ => (hw k w fun _ => rfl).2.2.2

end ThreadSys

end ZenoFront
