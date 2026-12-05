/-
Copyright (c) 2026 Hother. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ZenoFront.Threads.GraphFront

/-!
# The clique theorem from the graph theorem (Corollary 4.4 of the graph paper)

A network is a flight graph. A thread configuration on the flight graph of a network gives a
thread configuration of the network (`ThreadConfig`, Definition 5.23 of the note) with the same
routes and blocks: every way is replaced by the direct flight, or by `C_I → z → C_G` for the
city `z` of its first landing. If every way of the network is a shortest route
(`Network.WayShortest`, which the triangle inequality implies) the new ways last no longer, so
a timetable stays a timetable and ends no later, and the landings are among the old ones
(`GThreadConfig.exists_threadConfig`).

So Theorem 5.24(b) of the note follows from the theorem on flight graphs
(`Feasible.exists_threadConfig_of_gThreadConfig`): the graph theorem, then one shortening. The
proof in `Extract.lean` does the two steps at once.

## Main results

* `ZenoFront.Network.WayShortest.hop_le_pathDur`: a walk lasts at least the way of a
  configuration of the network.
* `ZenoFront.GThreadConfig.exists_threadConfig`: **Corollary 4.4**.
* `ZenoFront.Feasible.exists_threadConfig_of_gThreadConfig`: Theorem 5.24(b), from the graph
  theorem.
-/

@[expose] public section

namespace ZenoFront

variable {n p r : ℕ} {N : Network n}

/-- The city of the first landing of a way, `z₀` if it does not start with a landing in a
city. -/
def wayVia (z₀ : Fin n) : List (Loc n) → Fin n
  | .city x :: _ => x
  | _ => z₀

/-- A walk of a network from `C_I` that does not end there first lands in a city, `wayVia` of
its landings. -/
theorem exists_cons_of_isWalk_ci (z₀ : Fin n) {w : List (Loc n)} {b : Loc n}
    (hw : N.toGraph.IsWalk .ci w) (hend : walkEnd .ci w = b) (hb : b ≠ .ci) :
    ∃ w', w = .city (wayVia z₀ w) :: w' := by
  cases w with
  | nil => exact absurd hend.symm hb
  | cons x w' =>
    rcases x with _ | y | _
    · exact absurd hw.1 (by simp [Network.toGraph, Network.duration])
    · exact ⟨w', rfl⟩
    · exact absurd hw.1 (by simp [Network.toGraph, Network.duration])

/-- **A walk lasts at least the way of a configuration of the network**, and has its landings:
if every way is a shortest route, a walk of the network from `a`, other than `C_G`, to `b`,
other than `C_I`, lasts at least `Network.hop z a b` for the city `z` of its first landing, and
`hopLandings z a b` is among its central landings. -/
theorem Network.WayShortest.hop_le_pathDur (hW : N.WayShortest) (z₀ : Fin n) {a b : Loc n}
    {w : List (Loc n)} (hw : N.toGraph.IsWalk a w) (hend : walkEnd a w = b) (ha : a ≠ .cg)
    (hb : b ≠ .ci) :
    N.hop (wayVia z₀ w) a b ≤ pathDur N.toGraph (a :: w) ∧
      hopLandings (wayVia z₀ w) a b ≤ wayCities w := by
  have hz : a = .ci → b = .cg → ∃ (ℓ : Leg n 0) (rest : List (Leg n 0)),
      pathLegs N.toGraph (none : Option (Fin 0)) a 0 w = ℓ :: rest ∧
        ℓ.dst = .city (wayVia z₀ w) := fun ha' _ => by
    subst ha'
    obtain ⟨w', hw'⟩ := exists_cons_of_isWalk_ci z₀ hw hend hb
    rw [hw']
    exact ⟨_, _, rfl, rfl⟩
  have hfin := (finalLoc_pathLegs N.toGraph (none : Option (Fin 0)) w a 0).trans hend
  constructor
  · have := hW 0 (pathLegs N.toGraph (none : Option (Fin 0)) a 0 w) a b 0 (wayVia z₀ w)
      (fun ℓ hℓ => flies_of_mem_pathLegs N.toGraph none w a 0 hw hℓ)
      (isRoute_pathLegs N.toGraph none w a 0) hfin ha hb hz
    rw [endTime_pathLegs] at this
    omega
  · have := hopLandings_le_routeLandings hfin (wayVia z₀ w) hz
    rwa [routeLandings_pathLegs] at this

namespace GThreadConfig

variable (K : GThreadConfig n p r)

/-- The thread configuration of the network with the routes and the blocks of `K`: every way is
replaced by the direct flight, or by the two flights through the city of its first landing. -/
def toClique (z₀ : Fin n) : ThreadConfig n p r :=
  ⟨K.route, K.block, fun k j => wayVia z₀ (K.way k j)⟩

variable {K}

/-- Along a block, the configuration of the network with direct ways can fly what `K` flies,
arrives no later and lands among its landings. -/
theorem toClique_block (hW : N.WayShortest) (z₀ : Fin n) (dep : Fin r × ℕ → ℕ) (k : Fin p) :
    ∀ (fs : List (Fin r × ℕ)) (a : Loc n) (τ j : ℕ), a ≠ .cg → (∀ f ∈ fs, f ∈ K.flights) →
    K.WaysOK N.toGraph k a j fs →
    (K.BlockOK N.toGraph dep k a τ j fs → (K.toClique z₀).BlockOK N dep k a τ j fs) ∧
      (K.toClique z₀).blockArr N dep k a τ j fs ≤ K.blockArr N.toGraph dep k a τ j fs ∧
      (K.toClique z₀).blockLandings k a j fs ≤ K.blockLandings k j fs
  | [], a, τ, j, ha, _, hw => by
    obtain ⟨h₁, h₂⟩ := hW.hop_le_pathDur z₀ hw.1 hw.2.1 ha (by simp)
    exact ⟨fun _ => trivial, Nat.add_le_add_left h₁ τ, h₂⟩
  | f :: fs, a, τ, j, ha, hfs, hw => by
    have hf := hfs f List.mem_cons_self
    obtain ⟨h₁, h₂⟩ := hW.hop_le_pathDur z₀ hw.1.1 hw.1.2.1 ha (K.skel.orig_ne_ci hf)
    obtain ⟨ih₁, ih₂, ih₃⟩ := toClique_block hW z₀ dep k fs (K.dest f)
      (dep f + K.len N.toGraph f) (j + 1) (K.skel.dest_ne_cg f)
      (fun g hg => hfs g (List.mem_cons_of_mem _ hg)) hw.2
    refine ⟨fun hb => ⟨?_, ih₁ hb.2⟩, ih₂, ?_⟩
    · have := hb.1
      change τ + N.hop (wayVia z₀ (K.way k j)) a (K.orig f) ≤ dep f
      omega
    · exact add_le_add (add_le_add h₂ le_rfl) ih₃

/-- **Corollary 4.4 of the graph paper, for a given city.** If every way of the network is a
shortest route, a thread configuration that is valid on the flight graph of the network, with a
timetable, gives a valid thread configuration of the network with the same timetable, which
ends no later and lands among its landings. -/
theorem toClique_spec (hW : N.WayShortest) (z₀ : Fin n) (hK : K.Valid N.toGraph)
    {dep : Fin r × ℕ → ℕ} (hdep : K.IsTimetable N.toGraph dep) :
    (K.toClique z₀).Valid ∧ (K.toClique z₀).IsTimetable N dep ∧
      (K.toClique z₀).arrival N dep ≤ K.arrival N.toGraph dep ∧
      (K.toClique z₀).landings ≤ K.landings := by
  have hblock : ∀ k, _ := fun k => toClique_block hW z₀ dep k (K.block k) .ci 0 0 (by simp)
    (fun f hf => hK.mem_flights_of_mem hf) (hK.ways k)
  refine ⟨⟨fun κ hnil => ?_, hK.route_nodup, hK.blocks⟩,
    ⟨fun k => (hblock k).1 (hdep.block k), hdep.thread⟩,
    Finset.sup_mono_fun fun k _ => (hblock k).2.1,
    Finset.sum_le_sum fun k _ => (hblock k).2.2⟩
  -- a route has a city: a network has no flight from `C_G` to `C_I`
  have hnil' : K.route κ = [] := hnil
  have := hK.flight (κ, 0) (K.skel.mem_flights.mpr (Nat.zero_le _))
  simp [skel, ThreadConfig.dest, hnil', Network.toGraph, Network.duration] at this

/-- **Corollary 4.4 of the graph paper (the clique).** If every way of the network is a
shortest route (`Network.WayShortest`, which (AΔ) implies), a thread configuration that is
valid on the flight graph of the network, with a timetable, gives a valid thread configuration
of the network (Definition 5.23) with the same timetable, which ends no later and whose
landings are among its own. -/
theorem exists_threadConfig (hW : N.WayShortest) (hK : K.Valid N.toGraph)
    {dep : Fin r × ℕ → ℕ} (hdep : K.IsTimetable N.toGraph dep) :
    ∃ K' : ThreadConfig n p r, K'.Valid ∧ K'.IsTimetable N dep ∧
      K'.arrival N dep ≤ K.arrival N.toGraph dep ∧ K'.landings ≤ K.landings := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · -- no city: no plane can reach `C_G`, so there is no plane
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · refine ⟨⟨K.route, K.block, fun k => k.elim0⟩, ⟨fun κ hnil => ?_, hK.route_nodup,
        hK.blocks⟩, ⟨fun k => k.elim0, hdep.thread⟩, by simp [ThreadConfig.arrival],
        by simp [ThreadConfig.landings]⟩
      have hnil' : K.route κ = [] := hnil
      have := hK.flight (κ, 0) (K.skel.mem_flights.mpr (Nat.zero_le _))
      simp [skel, ThreadConfig.dest, hnil', Network.toGraph, Network.duration] at this
    · exfalso
      have hway := hK.isWay_way ⟨0, hp⟩ (Nat.zero_le _)
      have hne : K.wayTo ⟨0, hp⟩ 0 ≠ .ci := by
        unfold wayTo
        split
        · exact K.skel.orig_ne_ci (hK.mem_flights_of_getElem? (by assumption))
        · simp
      obtain ⟨hw, hend, -⟩ := hway
      cases hwk : K.way ⟨0, hp⟩ 0 with
      | nil =>
        rw [hwk] at hend
        exact hne hend.symm
      | cons x w' =>
        rw [hwk] at hw
        rcases x with _ | y | _
        · exact absurd hw.1 (by simp [wayFrom, Network.toGraph, Network.duration])
        · exact y.elim0
        · exact absurd hw.1 (by simp [wayFrom, Network.toGraph, Network.duration])
  · exact ⟨K.toClique ⟨0, hn⟩, toClique_spec hW ⟨0, hn⟩ hK hdep⟩

end GThreadConfig

/-- **Theorem 5.24(b) of the note, from the theorem on flight graphs** (Corollary 4.4 of the
graph paper). If every way of the network is a shortest route and its flights of duration `0`
between different locations form no closed walk, every feasible plan with `p` planes and
`p + r` passengers gives a valid thread configuration with a timetable, no later, whose
landings are among the plan's: the thread configuration on the flight graph of the network that
`GFeasible.exists_gThreadConfig` gives, with its ways made direct. This is the statement of
`Feasible.exists_threadConfig_of_wayShortest`, proved through the flight graph. -/
theorem Feasible.exists_threadConfig_of_gThreadConfig (hW : N.WayShortest) (hZ : N.ZeroAcyclic)
    {P : Plan n (p + r) p} (hP : Feasible N P) :
    ∃ K : ThreadConfig n p r, K.Valid ∧ ∃ dep, K.IsTimetable N dep ∧
      K.arrival N dep ≤ planMakespan P ∧ K.landings ≤ planLandings P := by
  obtain ⟨K, hK, dep, hdep, harr, hland⟩ :=
    ((feasible_iff_gFeasible N P).mp hP).exists_gThreadConfig (U := N.toGraph) hZ
  obtain ⟨K', hK', hdep', harr', hland'⟩ := K.exists_threadConfig hW hK hdep
  exact ⟨K', hK', dep, hdep', harr'.trans harr, hland'.trans hland⟩

end ZenoFront
