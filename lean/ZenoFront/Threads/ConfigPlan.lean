/-
Copyright (c) 2026 Hother. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ZenoFront.Threads.Config
public import ZenoFront.Symmetric.Achievability

/-!
# The planes of a thread configuration

The plane of a block flies from `C_I` to the origin of its first flight, the flight, to the origin
of the next one, and so on, and to `C_G` after the last one (`ThreadConfig.blockLegs`). The
flights of the routes are flown empty; the legs of the `j`-th way of plane `k` carry the
passenger `lab k j`, which `ConfigPax.lean` chooses.

## Main definitions

* `ZenoFront.hopLegs`: the legs of the way from `a` to `b`: none, the direct flight, or
  `C_I → z → C_G`.
* `ZenoFront.ThreadConfig.blockLegs`, `ZenoFront.ThreadConfig.plan`: the legs of a plane, and the
  plan.

## Main results

* `ZenoFront.ThreadConfig.Valid.planeFeasible_plan`: with a timetable, every plane flies flights,
  from `C_I` at time `0` to `C_G`.
* `ZenoFront.ThreadConfig.Valid.planLandings_plan`, `ZenoFront.ThreadConfig.planMakespan_plan`:
  the landings of the plan are those of the configuration, and its makespan the latest arrival of
  the timetable.
-/

@[expose] public section

namespace ZenoFront

variable {n p r t : ℕ}

/-! ### The way from one location to another -/

/-- The legs of the way from `a` to `b` that starts at `τ` with the passenger `π`. -/
def hopLegs (N : Network n) (z : Fin n) (a b : Loc n) (τ : ℕ) (π : Option (Fin t)) :
    List (Leg n t) :=
  if a = b then [] else
    match N.duration a b with
    | some δ => [⟨a, b, τ, τ + δ, π⟩]
    | none => [⟨a, .city z, τ, τ + N.d z, π⟩, ⟨.city z, b, τ + N.d z, τ + N.d z + N.dbar z, π⟩]

section HopLegs

variable (N : Network n) (z : Fin n) (a b : Loc n) (τ : ℕ) (π : Option (Fin t))

theorem isRoute_hopLegs : IsRoute a τ (hopLegs N z a b τ π) := by
  unfold hopLegs
  split
  · trivial
  · split <;> simp

theorem finalLoc_hopLegs : finalLoc a (hopLegs N z a b τ π) = b := by
  unfold hopLegs
  split
  · simpa
  · split <;> simp

theorem endTime_hopLegs : endTime τ (hopLegs N z a b τ π) = τ + N.hop z a b := by
  by_cases hab : a = b
  · simp [hopLegs, Network.hop, hab]
  · cases h : N.duration a b <;> simp [hopLegs, Network.hop, hab, h, Nat.add_assoc]

theorem pax_of_mem_hopLegs {ℓ : Leg n t} (h : ℓ ∈ hopLegs N z a b τ π) : ℓ.pax = π := by
  unfold hopLegs at h
  split at h
  · simp at h
  · split at h
    · rw [List.mem_singleton.mp h]
    · rcases List.mem_cons.mp h with rfl | h
      · rfl
      · rw [List.mem_singleton.mp h]

variable {a b}

/-- A way from a location other than `C_G` to a location other than `C_I` is made of flights. -/
theorem flies_of_mem_hopLegs (ha : a ≠ .cg) (hb : b ≠ .ci) {ℓ : Leg n t}
    (h : ℓ ∈ hopLegs N z a b τ π) : Flies N ℓ := by
  unfold hopLegs at h
  split at h
  · simp at h
  · split at h
    next δ hδ =>
      rw [List.mem_singleton.mp h]
      exact ⟨δ, hδ, rfl⟩
    next hnone =>
      obtain rfl : a = .ci := by
        rcases a with _ | x | _ <;> rcases b with _ | y | _ <;> simp_all [Network.duration]
      obtain rfl : b = .cg := by
        rcases b with _ | y | _ <;> simp_all [Network.duration]
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨_, rfl, rfl⟩
      · rw [List.mem_singleton.mp h]
        exact ⟨_, rfl, rfl⟩

theorem routeLandings_hopLegs (ha : a ≠ .cg) (hb : b ≠ .ci) :
    routeLandings (hopLegs N z a b τ π) = hopLandings z a b := by
  unfold hopLegs hopLandings
  split
  · rfl
  · rcases a with _ | x | _ <;> rcases b with _ | y | _ <;>
      simp_all [Network.duration, routeLandings]

end HopLegs

namespace ThreadConfig

variable (K : ThreadConfig n p r)

/-- The legs of the plane `k`, in `a` at time `τ`, with the flights `fs` to fly, the first of
them being the `j`-th of its block; its `i`-th way carries the passenger `lab i`. -/
def blockLegs (N : Network n) (dep : Fin r × ℕ → ℕ) (k : Fin p) (lab : ℕ → Option (Fin t)) :
    Loc n → ℕ → ℕ → List (Fin r × ℕ) → List (Leg n t)
  | a, τ, j, [] => hopLegs N (K.via k j) a .cg τ (lab j)
  | a, τ, j, f :: fs => hopLegs N (K.via k j) a (K.orig f) τ (lab j) ++
      ⟨K.orig f, K.dest f, dep f, dep f + K.len N f, none⟩ ::
        blockLegs N dep k lab (K.dest f) (dep f + K.len N f) (j + 1) fs

/-- The plan of a configuration, for the departures `dep` and the passengers `lab`. -/
def plan (N : Network n) (dep : Fin r × ℕ → ℕ) (lab : Fin p → ℕ → Option (Fin t)) :
    Plan n t p :=
  fun k => K.blockLegs N dep k (lab k) .ci 0 0 (K.block k)

variable {K} {N : Network n} {dep : Fin r × ℕ → ℕ} (k : Fin p) (lab : ℕ → Option (Fin t))

theorem Valid.flies_of_mem_blockLegs (hK : K.Valid) : ∀ (fs : List (Fin r × ℕ)) (a : Loc n)
    (τ j : ℕ), a ≠ .cg → (∀ f ∈ fs, f ∈ K.flights) →
    ∀ ℓ ∈ K.blockLegs N dep k lab a τ j fs, Flies N ℓ
  | [], a, τ, j, ha, _, ℓ, hℓ => flies_of_mem_hopLegs N _ τ _ ha (by simp) hℓ
  | f :: fs, a, τ, j, ha, hfs, ℓ, hℓ => by
    have hf := hfs f List.mem_cons_self
    rcases List.mem_append.mp hℓ with hℓ | hℓ
    · exact flies_of_mem_hopLegs N _ τ _ ha (K.orig_ne_ci hf) hℓ
    · rcases List.mem_cons.mp hℓ with rfl | hℓ
      · exact ⟨_, hK.duration_eq N hf, rfl⟩
      · exact hK.flies_of_mem_blockLegs fs _ _ _ (K.dest_ne_cg f)
          (fun g hg => hfs g (List.mem_cons_of_mem _ hg)) ℓ hℓ

theorem isRoute_blockLegs : ∀ (fs : List (Fin r × ℕ)) (a : Loc n) (τ j : ℕ),
    K.BlockOK N dep k a τ j fs → IsRoute a τ (K.blockLegs N dep k lab a τ j fs)
  | [], a, τ, j, _ => isRoute_hopLegs N _ a _ τ _
  | f :: fs, a, τ, j, h => by
    rw [blockLegs, isRoute_append, finalLoc_hopLegs, endTime_hopLegs]
    exact ⟨isRoute_hopLegs N _ a _ τ _, rfl, h.1, isRoute_blockLegs fs _ _ _ h.2⟩

theorem finalLoc_blockLegs : ∀ (fs : List (Fin r × ℕ)) (a : Loc n) (τ j : ℕ),
    finalLoc a (K.blockLegs N dep k lab a τ j fs) = .cg
  | [], a, τ, j => finalLoc_hopLegs N _ a _ τ _
  | f :: fs, a, τ, j => by
    rw [blockLegs, finalLoc_append, finalLoc_cons]
    exact finalLoc_blockLegs fs _ _ _

theorem endTime_blockLegs : ∀ (fs : List (Fin r × ℕ)) (a : Loc n) (τ j : ℕ),
    endTime τ (K.blockLegs N dep k lab a τ j fs) = K.blockArr N dep k a τ j fs
  | [], a, τ, j => endTime_hopLegs N _ a _ τ _
  | f :: fs, a, τ, j => by
    rw [blockLegs, endTime_append, endTime_cons, blockArr]
    exact endTime_blockLegs fs _ _ _

theorem Valid.routeLandings_blockLegs (hK : K.Valid) : ∀ (fs : List (Fin r × ℕ)) (a : Loc n)
    (τ j : ℕ), a ≠ .cg → (∀ f ∈ fs, f ∈ K.flights) →
    routeLandings (K.blockLegs N dep k lab a τ j fs) = K.blockLandings k a j fs
  | [], a, τ, j, ha, _ => routeLandings_hopLegs N _ τ _ ha (by simp)
  | f :: fs, a, τ, j, ha, hfs => by
    have hf := hfs f List.mem_cons_self
    rw [blockLegs, routeLandings_append, routeLandings_hopLegs N _ τ _ ha (K.orig_ne_ci hf),
      blockLandings, add_assoc]
    congr 1
    have ih := hK.routeLandings_blockLegs fs (K.dest f) (dep f + K.len N f) (j + 1)
      (K.dest_ne_cg f) fun g hg => hfs g (List.mem_cons_of_mem _ hg)
    rw [← ih]
    cases K.dest f <;> simp [routeLandings, Loc.cities]

variable (lab : Fin p → ℕ → Option (Fin t))

/-- **The planes of a configuration.** With a timetable, every plane of the plan flies flights,
from `C_I` at time `0`, and ends in `C_G`. -/
theorem Valid.planeFeasible_plan (hK : K.Valid) (hdep : K.IsTimetable N dep) (k : Fin p) :
    PlaneFeasible N (K.plan N dep lab k) where
  flies := hK.flies_of_mem_blockLegs k (lab k) _ _ _ _ (by simp) fun _ hf =>
    hK.blocks.mem_iff.mp (List.mem_flatMap.mpr ⟨k, List.mem_finRange k, hf⟩)
  route := isRoute_blockLegs k (lab k) _ _ _ _ (hdep.block k)
  ends := finalLoc_blockLegs k (lab k) _ _ _ _

/-- The landings of the plan of a configuration are those of the configuration. -/
theorem Valid.planLandings_plan (hK : K.Valid) :
    planLandings (K.plan N dep lab) = K.landings :=
  Finset.sum_congr rfl fun k _ =>
    hK.routeLandings_blockLegs k (lab k) _ _ _ _ (by simp) fun _ hf =>
      hK.blocks.mem_iff.mp (List.mem_flatMap.mpr ⟨k, List.mem_finRange k, hf⟩)

/-- The makespan of the plan of a configuration is the latest arrival of its planes. -/
theorem planMakespan_plan : planMakespan (K.plan N dep lab) = K.arrival N dep :=
  Finset.sup_congr rfl fun k _ => endTime_blockLegs k (lab k) _ _ _ _

end ThreadConfig

end ZenoFront
