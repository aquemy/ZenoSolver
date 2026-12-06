/-
Copyright (c) 2026 Hother. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ZenoFront.Threads.GraphConfig
public import ZenoFront.Threads.BlockSystem

/-!
# The makespan of a thread configuration on a flight graph is a longest walk

The timetables of a thread configuration on a flight graph (`GThreadConfig`, Definition 5.34 of
the note) are the solutions of the difference constraints of a precedence graph, as on a
network (`Threads/Precedence.lean`). The graph is that of the block system of the configuration
(`Threads/BlockSystem.lean`), in which the duration of the `j`-th way of a plane is the flight
time `|W|` of the simple path that it flies, read on its list of landings, in place of
`h(a, b)`. So the arcs are

* `e_{i+1} → e_i` of weight `-ℓ_i` along every route;
* for the block `(f₁, …, f_j)` of a plane with the ways `W₀, …, W_j`: source `→ f₁` of weight
  `|W₀|`, `f_i → f_{i+1}` of weight `ℓ(f_i) + |W_i|` and `f_j →` sink of weight
  `ℓ(f_j) + |W_j|`; for a plane without block, source `→` sink of weight `|W₀|`.

Nothing is proved again: every statement is the one of `BlockSystem.lean` for `GThreadConfig.sys`.

## Main definitions

* `ZenoFront.GThreadConfig.sys`: the block system of a configuration on a flight graph.
* `ZenoFront.GThreadConfig.arcs`: the arcs of the precedence graph.
* `ZenoFront.GThreadConfig.makespanLP`: the makespan computed by the Bellman–Ford iteration.

## Main results

* `ZenoFront.GThreadConfig.feasible_pot_iff`: departures are a timetable with every plane in
  `C_G` by `M` iff they solve the constraints of the graph, with `0` at the source and `M` at
  the sink.
* `ZenoFront.GThreadConfig.Valid.exists_isTimetable_iff_noPosCycle`: a valid configuration has a
  timetable iff no closed walk of its precedence graph has a positive weight.
* `ZenoFront.GThreadConfig.Valid.makespan_eq_makespanLP`: the makespan, defined as the least
  latest arrival over the timetables, is the computed one.
* `ZenoFront.GThreadConfig.Valid.isGreatest_weight_of_makespan_eq`: a finite makespan is the
  largest weight of a walk from the source to the sink.
-/

@[expose] public section

namespace ZenoFront

open LongestPath

namespace GThreadConfig

variable {n p r : ℕ} (K : GThreadConfig n p r) (U : FlightGraph n)

/-- **The block system of a configuration on a flight graph**: the duration of a way is the
flight time of its simple path. -/
def sys : BlockSys n p r where
  rlen κ := (K.route κ).length
  block := K.block
  orig := K.orig
  dest := K.dest
  len := K.len U
  gap k j a _ := pathDur U (a :: K.way k j)

/-- **The precedence graph** of a configuration on a flight graph. -/
def arcs : List (Arc (PNode r)) := (K.sys U).arcs

/-- The table of the Bellman–Ford iteration on the precedence graph, from the source, after as
many rounds as there are arcs. -/
def lpTable : PNode r → WithBot ℤ := (K.sys U).lpTable

/-- **The makespan as a longest walk**, computed: if the table is closed, its value at the sink
(the largest weight of a walk from the source to the sink; `0` without plane), and `⊤`
otherwise. -/
def makespanLP : WithTop ℕ := (K.sys U).makespanLP

variable {K U}

/-! ### The block system has the same timetables -/

theorem blockOK_sys (dep : Fin r × ℕ → ℕ) (k : Fin p) :
    ∀ (fs : List (Fin r × ℕ)) (a : Loc n) (τ j : ℕ),
      (K.sys U).BlockOK dep k a τ j fs ↔ K.BlockOK U dep k a τ j fs
  | [], _, _, _ => Iff.rfl
  | _ :: fs, _, _, j => and_congr Iff.rfl (blockOK_sys dep k fs _ _ (j + 1))

theorem blockArr_sys (dep : Fin r × ℕ → ℕ) (k : Fin p) :
    ∀ (fs : List (Fin r × ℕ)) (a : Loc n) (τ j : ℕ),
      (K.sys U).blockArr dep k a τ j fs = K.blockArr U dep k a τ j fs
  | [], _, _, _ => rfl
  | _ :: fs, _, _, j => blockArr_sys dep k fs _ _ (j + 1)

theorem isTimetable_sys {dep : Fin r × ℕ → ℕ} :
    (K.sys U).IsTimetable dep ↔ K.IsTimetable U dep :=
  ⟨fun h => ⟨fun k => (blockOK_sys dep k _ _ _ _).mp (h.block k), h.thread⟩,
    fun h => ⟨fun k => (blockOK_sys dep k _ _ _ _).mpr (h.block k), h.thread⟩⟩

theorem arrival_sys (dep : Fin r × ℕ → ℕ) : (K.sys U).arrival dep = K.arrival U dep :=
  Finset.sup_congr rfl fun k _ => blockArr_sys dep k _ _ _ _

theorem makespan_sys : (K.sys U).makespan = K.makespan U :=
  le_antisymm
    (le_iInf (f := fun d : {dep // K.IsTimetable U dep} => (K.arrival U d.1 : WithTop ℕ))
      fun d => arrival_sys (U := U) d.1 ▸ (isTimetable_sys.mpr d.2).makespan_le)
    (le_iInf (f := fun d : {dep // (K.sys U).IsTimetable dep} =>
        ((K.sys U).arrival d.1 : WithTop ℕ))
      fun d => arrival_sys (U := U) d.1 ▸ (isTimetable_sys.mp d.2).makespan_le)

/-- Every flight of a valid configuration is in a block. -/
theorem Valid.covered (hK : K.Valid U) : (K.sys U).Covered := fun κ i hi => by
  obtain ⟨k, j, hj⟩ := hK.exists_getElem? ((K.skel.mem_flights (f := (κ, i))).mpr hi)
  exact ⟨k, List.mem_of_getElem? hj⟩

/-! ### Timetables are the solutions, and the makespan is computed -/

/-- **Timetables are the solutions of the precedence graph**: departures are a timetable with
every plane in `C_G` by `M` iff, with `0` at the source and `M` at the sink, they satisfy the
constraints of the arcs. -/
theorem feasible_pot_iff (dep : Fin r × ℕ → ℕ) (M : ℤ) :
    LongestPath.Feasible (K.arcs U) (PNode.pot dep M) ↔
      K.IsTimetable U dep ∧ ∀ k, (K.blockArr U dep k .ci 0 0 (K.block k) : ℤ) ≤ M := by
  rw [arcs, BlockSys.feasible_pot_iff, isTimetable_sys]
  simp only [blockArr_sys]
  rfl

/-- **A solution of the precedence graph of a valid configuration gives a timetable** with
every plane in `C_G` by the value of the sink. -/
theorem Valid.exists_isTimetable_of_feasible (hK : K.Valid U) {x : PNode r → ℤ}
    (hx : LongestPath.Feasible (K.arcs U) x) (hs : x .src = 0) :
    ∃ dep, K.IsTimetable U dep ∧ ∀ k, (K.blockArr U dep k .ci 0 0 (K.block k) : ℤ) ≤ x .snk := by
  obtain ⟨dep, hdep, harr⟩ := hK.covered.exists_isTimetable_of_feasible hx hs
  exact ⟨dep, isTimetable_sys.mp hdep, fun k => blockArr_sys (U := U) dep k _ _ _ _ ▸ harr k⟩

/-- **A valid configuration has a timetable iff no closed walk of its precedence graph has a
positive weight.** -/
theorem Valid.exists_isTimetable_iff_noPosCycle (hK : K.Valid U) :
    (∃ dep, K.IsTimetable U dep) ↔ NoPosCycle (K.arcs U) := by
  rw [arcs, ← hK.covered.exists_isTimetable_iff_noPosCycle]
  simp only [isTimetable_sys]

/-- A valid configuration has a timetable iff its table is closed, which is decidable. -/
theorem Valid.exists_isTimetable_iff_closed (hK : K.Valid U) :
    (∃ dep, K.IsTimetable U dep) ↔ Closed (K.arcs U) (K.lpTable U) := by
  rw [arcs, lpTable, ← hK.covered.exists_isTimetable_iff_closed]
  simp only [isTimetable_sys]

/-- **The makespan is a longest walk, computed.** The makespan of a valid configuration on a
flight graph, the least latest arrival over its timetables, is the value that the Bellman–Ford
iteration gives: the value of the closed table at the sink, and `⊤` if the table is not
closed. -/
theorem Valid.makespan_eq_makespanLP (hK : K.Valid U) : K.makespan U = K.makespanLP U := by
  rw [← makespan_sys]
  exact hK.covered.makespan_eq_makespanLP

/-- **A finite makespan is the largest weight of a walk from the source to the sink** of the
precedence graph, for a valid configuration with at least one plane. -/
theorem Valid.isGreatest_weight_of_makespan_eq (hK : K.Valid U) (hp : 0 < p) {M : ℕ}
    (h : K.makespan U = M) :
    IsGreatest {w | ∃ l, IsWalk (K.arcs U) .src l .snk ∧ weight l = w} (M : ℤ) := by
  rw [← makespan_sys] at h
  exact hK.covered.isGreatest_weight_of_makespan_eq hp h

end GThreadConfig

end ZenoFront
