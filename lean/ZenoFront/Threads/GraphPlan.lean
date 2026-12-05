/-
Copyright (c) 2026 Hother. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ZenoFront.Threads.GraphConfig
public import ZenoFront.Symmetric.Achievability

/-!
# The planes of a thread configuration on a flight graph

The plane of a block flies its way from `C_I` to the origin of its first flight, the flight, its
way to the origin of the next one, and so on, and its way to `C_G` after the last one
(`GThreadConfig.blockLegs`). Every flight of a way leaves when the previous one arrives
(`pathLegs`). The flights of the routes are flown empty; the legs of the `j`-th way of plane `k`
carry the passenger `lab k j`, which `GraphPax.lean` chooses.

## Main definitions

* `ZenoFront.pathLegs`: the legs of a walk given by its landings.
* `ZenoFront.GThreadConfig.blockLegs`, `ZenoFront.GThreadConfig.plan`: the legs of a plane, and
  the plan.

## Main results

* `ZenoFront.GThreadConfig.Valid.gPlaneFeasible_plan`: with a timetable, every plane flies
  flights of the graph, from `C_I` at time `0` to `C_G`.
* `ZenoFront.GThreadConfig.planLandings_plan`, `ZenoFront.GThreadConfig.planMakespan_plan`: the
  landings of the plan are those of the configuration, and its makespan the latest arrival of
  the timetable.
-/

@[expose] public section

namespace ZenoFront

variable {n p r t : ℕ}

/-! ### The legs of a walk -/

/-- The legs of the walk from `a` with the landings `w` that starts at `τ` with the passenger
`π`: every flight leaves when the previous one arrives. -/
def pathLegs (U : FlightGraph n) (π : Option (Fin t)) : Loc n → ℕ → List (Loc n) → List (Leg n t)
  | _, _, [] => []
  | a, τ, b :: w => ⟨a, b, τ, τ + (U.dur a b).getD 0, π⟩ ::
      pathLegs U π b (τ + (U.dur a b).getD 0) w

section PathLegs

variable (U : FlightGraph n) (π : Option (Fin t))

theorem isRoute_pathLegs : ∀ (w : List (Loc n)) (a : Loc n) (τ : ℕ),
    IsRoute a τ (pathLegs U π a τ w)
  | [], _, _ => trivial
  | b :: w, _, _ => ⟨rfl, le_rfl, isRoute_pathLegs w b _⟩

theorem finalLoc_pathLegs : ∀ (w : List (Loc n)) (a : Loc n) (τ : ℕ),
    finalLoc a (pathLegs U π a τ w) = walkEnd a w
  | [], _, _ => rfl
  | b :: w, _, _ => finalLoc_pathLegs w b _

theorem endTime_pathLegs : ∀ (w : List (Loc n)) (a : Loc n) (τ : ℕ),
    endTime τ (pathLegs U π a τ w) = τ + pathDur U (a :: w)
  | [], _, _ => rfl
  | b :: w, a, τ => by
    rw [pathLegs, endTime_cons, endTime_pathLegs w b, pathDur_cons_cons, Nat.add_assoc]

theorem pax_of_mem_pathLegs {ℓ : Leg n t} : ∀ (w : List (Loc n)) (a : Loc n) (τ : ℕ),
    ℓ ∈ pathLegs U π a τ w → ℓ.pax = π
  | [], _, _, h => by simp [pathLegs] at h
  | b :: w, a, τ, h => by
    rcases List.mem_cons.mp h with rfl | h
    · rfl
    · exact pax_of_mem_pathLegs w b _ h

/-- The legs of a walk of the graph are flights of the graph. -/
theorem flies_of_mem_pathLegs {ℓ : Leg n t} : ∀ (w : List (Loc n)) (a : Loc n) (τ : ℕ),
    U.IsWalk a w → ℓ ∈ pathLegs U π a τ w → GFlies U ℓ
  | [], _, _, _, h => by simp [pathLegs] at h
  | b :: w, a, τ, hw, h => by
    rcases List.mem_cons.mp h with rfl | h
    · obtain ⟨δ, hδ⟩ := Option.isSome_iff_exists.mp hw.1
      exact ⟨δ, hδ, by simp [hδ]⟩
    · exact flies_of_mem_pathLegs w b _ hw.2 h

theorem routeLandings_pathLegs : ∀ (w : List (Loc n)) (a : Loc n) (τ : ℕ),
    routeLandings (pathLegs U π a τ w) = wayCities w
  | [], _, _ => rfl
  | b :: w, a, τ => by
    rw [pathLegs, routeLandings_cons, routeLandings_pathLegs w b, wayCities_cons]

theorem filter_pathLegs (π' : Fin t) (a : Loc n) (τ : ℕ) (w : List (Loc n)) :
    (pathLegs U π a τ w).filter (fun ℓ => decide (ℓ.pax = some π')) =
      if π = some π' then pathLegs U π a τ w else [] := by
  split_ifs with h
  · exact List.filter_eq_self.mpr fun ℓ hℓ => by simp [pax_of_mem_pathLegs U π w a τ hℓ, h]
  · exact List.filter_eq_nil_iff.mpr fun ℓ hℓ => by simp [pax_of_mem_pathLegs U π w a τ hℓ, h]

end PathLegs

namespace GThreadConfig

variable (K : GThreadConfig n p r)

/-- The legs of the plane `k`, in `a` at time `τ`, with the flights `fs` to fly, the first of
them being the `j`-th of its block; its `i`-th way carries the passenger `lab i`. -/
def blockLegs (U : FlightGraph n) (dep : Fin r × ℕ → ℕ) (k : Fin p) (lab : ℕ → Option (Fin t)) :
    Loc n → ℕ → ℕ → List (Fin r × ℕ) → List (Leg n t)
  | a, τ, j, [] => pathLegs U (lab j) a τ (K.way k j)
  | a, τ, j, f :: fs => pathLegs U (lab j) a τ (K.way k j) ++
      ⟨K.orig f, K.dest f, dep f, dep f + K.len U f, none⟩ ::
        blockLegs U dep k lab (K.dest f) (dep f + K.len U f) (j + 1) fs

/-- The plan of a configuration, for the departures `dep` and the passengers `lab`. -/
def plan (U : FlightGraph n) (dep : Fin r × ℕ → ℕ) (lab : Fin p → ℕ → Option (Fin t)) :
    Plan n t p :=
  fun k => K.blockLegs U dep k (lab k) .ci 0 0 (K.block k)

variable {K} {U : FlightGraph n} {dep : Fin r × ℕ → ℕ} (k : Fin p) (lab : ℕ → Option (Fin t))

theorem flies_of_mem_blockLegs : ∀ (fs : List (Fin r × ℕ)) (a : Loc n) (τ j : ℕ),
    K.WaysOK U k a j fs → (∀ f ∈ fs, U.dur (K.orig f) (K.dest f) = some (K.len U f)) →
    ∀ ℓ ∈ K.blockLegs U dep k lab a τ j fs, GFlies U ℓ
  | [], a, τ, j, hw, _, ℓ, hℓ => flies_of_mem_pathLegs U _ _ a τ hw.1 hℓ
  | f :: fs, a, τ, j, hw, hfs, ℓ, hℓ => by
    rcases List.mem_append.mp hℓ with hℓ | hℓ
    · exact flies_of_mem_pathLegs U _ _ a τ hw.1.1 hℓ
    · rcases List.mem_cons.mp hℓ with rfl | hℓ
      · exact ⟨_, hfs f List.mem_cons_self, rfl⟩
      · exact flies_of_mem_blockLegs fs _ _ _ hw.2
          (fun g hg => hfs g (List.mem_cons_of_mem _ hg)) ℓ hℓ

theorem isRoute_blockLegs : ∀ (fs : List (Fin r × ℕ)) (a : Loc n) (τ j : ℕ),
    K.WaysOK U k a j fs → K.BlockOK U dep k a τ j fs →
    IsRoute a τ (K.blockLegs U dep k lab a τ j fs)
  | [], a, τ, j, _, _ => isRoute_pathLegs U _ _ a τ
  | f :: fs, a, τ, j, hw, h => by
    rw [blockLegs, isRoute_append, finalLoc_pathLegs, endTime_pathLegs, hw.1.2.1]
    exact ⟨isRoute_pathLegs U _ _ a τ, rfl, h.1, isRoute_blockLegs fs _ _ _ hw.2 h.2⟩

theorem finalLoc_blockLegs : ∀ (fs : List (Fin r × ℕ)) (a : Loc n) (τ j : ℕ),
    K.WaysOK U k a j fs → finalLoc a (K.blockLegs U dep k lab a τ j fs) = .cg
  | [], a, τ, j, hw => (finalLoc_pathLegs U _ _ a τ).trans hw.2.1
  | f :: fs, a, τ, j, hw => by
    rw [blockLegs, finalLoc_append, finalLoc_cons]
    exact finalLoc_blockLegs fs _ _ _ hw.2

theorem endTime_blockLegs : ∀ (fs : List (Fin r × ℕ)) (a : Loc n) (τ j : ℕ),
    endTime τ (K.blockLegs U dep k lab a τ j fs) = K.blockArr U dep k a τ j fs
  | [], a, τ, j => endTime_pathLegs U _ _ a τ
  | f :: fs, a, τ, j => by
    rw [blockLegs, endTime_append, endTime_cons, blockArr]
    exact endTime_blockLegs fs _ _ _

theorem routeLandings_blockLegs : ∀ (fs : List (Fin r × ℕ)) (a : Loc n) (τ j : ℕ),
    routeLandings (K.blockLegs U dep k lab a τ j fs) = K.blockLandings k j fs
  | [], a, τ, j => routeLandings_pathLegs U _ _ a τ
  | f :: fs, a, τ, j => by
    rw [blockLegs, routeLandings_append, routeLandings_pathLegs, routeLandings_cons,
      routeLandings_blockLegs fs, blockLandings, add_assoc]

variable (lab : Fin p → ℕ → Option (Fin t))

/-- **The planes of a configuration.** With a timetable, every plane of the plan flies flights
of the graph, from `C_I` at time `0`, and ends in `C_G`. -/
theorem Valid.gPlaneFeasible_plan (hK : K.Valid U) (hdep : K.IsTimetable U dep) (k : Fin p) :
    GPlaneFeasible U (K.plan U dep lab k) where
  flies := flies_of_mem_blockLegs k (lab k) _ _ _ _ (hK.ways k) fun _ hf =>
    hK.dur_eq (hK.mem_flights_of_mem hf)
  route := isRoute_blockLegs k (lab k) _ _ _ _ (hK.ways k) (hdep.block k)
  ends := finalLoc_blockLegs k (lab k) _ _ _ _ (hK.ways k)

/-- The landings of the plan of a configuration are those of the configuration. -/
theorem planLandings_plan : planLandings (K.plan U dep lab) = K.landings :=
  Finset.sum_congr rfl fun k _ => routeLandings_blockLegs k (lab k) _ _ _ _

/-- The makespan of the plan of a configuration is the latest arrival of its planes. -/
theorem planMakespan_plan : planMakespan (K.plan U dep lab) = K.arrival U dep :=
  Finset.sup_congr rfl fun k _ => endTime_blockLegs k (lab k) _ _ _ _

end GThreadConfig

end ZenoFront
