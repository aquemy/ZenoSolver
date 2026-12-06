/-
Copyright (c) 2026 Hother. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ZenoFront.Threads.BlockSystem

/-!
# The makespan of a thread configuration is a longest walk

The timetables of a thread configuration are the solutions of a system of difference
constraints (Definition 5.26 of the note; in Definition 2.1 of
`doc/theory/thread-configurations.md`, "the makespan is a longest path"). The *precedence graph* has
a source, a sink and the flights as vertices, and the arcs

* `e_{i+1} → e_i` of weight `-ℓ_i` along every route (the thread does not wait forward);
* for the block `(f₁, …, f_j)` of a plane: source `→ f₁` of weight `h(C_I, o(f₁))`,
  `f_i → f_{i+1}` of weight `ℓ(f_i) + h(v(f_i), o(f_{i+1}))` and `f_j →` sink of weight
  `ℓ(f_j) + h(v(f_j), C_G)`; for a plane without block, source `→` sink of weight `w_z`.

The graph and its theorems are those of the block system of the configuration
(`Threads/BlockSystem.lean`, shared with the configurations on a flight graph), in which the
duration of a way is `h`: `ThreadConfig.sys`, `ThreadConfig.arcs_sys`.

## Main definitions

* `ZenoFront.ThreadConfig.sys`: the block system of a configuration on a network.
* `ZenoFront.ThreadConfig.arcs`: the arcs of the precedence graph.
* `ZenoFront.ThreadConfig.makespanLP`: the makespan computed by the Bellman–Ford iteration.

## Main results

* `ZenoFront.ThreadConfig.feasible_pot_iff`: departures are a timetable with every plane in
  `C_G` by `M` iff they solve the constraints of the graph, with `0` at the source and `M` at
  the sink.
* `ZenoFront.ThreadConfig.Valid.exists_isTimetable_iff_noPosCycle`: a valid configuration has a
  timetable iff no closed walk of its graph has a positive weight.
* `ZenoFront.ThreadConfig.Valid.makespan_eq_makespanLP`: the makespan, defined as the least
  latest arrival over the timetables, is the computed one.
* `ZenoFront.ThreadConfig.Valid.isGreatest_weight_of_makespan_eq`: a finite makespan is the
  largest weight of a walk from the source to the sink.
-/

@[expose] public section

namespace ZenoFront

open LongestPath

namespace ThreadConfig

variable {n p r : ℕ} (K : ThreadConfig n p r) (N : Network n)

/-- The arcs of the routes: `e_{i+1} → e_i` of weight `-ℓ_i`. -/
def threadArcs : List (Arc (PNode r)) :=
  (List.finRange r).flatMap fun k => (List.range (K.route k).length).map fun i =>
    (.fl (k, i + 1), .fl (k, i), -(K.len N (k, i) : ℤ))

/-- The arcs of the plane `k`, at the vertex `u` and in `a` a time `δ` after the departure of
`u`, before the flights `fs`, the first of them being the `j`-th of its block. -/
def blockArcs (k : Fin p) : Loc n → PNode r → ℤ → ℕ → List (Fin r × ℕ) → List (Arc (PNode r))
  | a, u, δ, j, [] => [(u, .snk, δ + N.hop (K.via k j) a .cg)]
  | a, u, δ, j, f :: fs => (u, .fl f, δ + N.hop (K.via k j) a (K.orig f)) ::
      blockArcs k (K.dest f) (.fl f) (K.len N f) (j + 1) fs

/-- **The precedence graph** of a configuration. -/
def arcs : List (Arc (PNode r)) :=
  K.threadArcs N ++ (List.finRange p).flatMap fun k => K.blockArcs N k .ci .src 0 0 (K.block k)

/-- The values of departures at the vertices: `0` at the source, `M` at the sink. -/
abbrev pot (dep : Fin r × ℕ → ℕ) (M : ℤ) : PNode r → ℤ := PNode.pot dep M

/-- **The block system of a configuration on a network**: the duration of a way is `h`. -/
def sys : BlockSys n p r where
  rlen κ := (K.route κ).length
  block := K.block
  orig := K.orig
  dest := K.dest
  len := K.len N
  gap k j a b := N.hop (K.via k j) a b

/-! ### The computed makespan -/

/-- The table of the Bellman–Ford iteration on the precedence graph, from the source, after as
many rounds as there are arcs. -/
def lpTable : PNode r → WithBot ℤ := dist (K.arcs N) .src (K.arcs N).length

/-- **The makespan as a longest walk**, computed: if the table is closed, its value at the sink
(the largest weight of a walk from the source to the sink; `0` without plane), and `⊤`
otherwise. -/
def makespanLP : WithTop ℕ :=
  if Closed (K.arcs N) (K.lpTable N) then (((K.lpTable N .snk).unbotD 0).toNat : WithTop ℕ) else ⊤

variable {K N}

/-! ### The block system has the same timetables and the same graph -/

theorem blockOK_sys (dep : Fin r × ℕ → ℕ) (k : Fin p) :
    ∀ (fs : List (Fin r × ℕ)) (a : Loc n) (τ j : ℕ),
      (K.sys N).BlockOK dep k a τ j fs ↔ K.BlockOK N dep k a τ j fs
  | [], _, _, _ => Iff.rfl
  | _ :: fs, _, _, j => and_congr Iff.rfl (blockOK_sys dep k fs _ _ (j + 1))

theorem blockArr_sys (dep : Fin r × ℕ → ℕ) (k : Fin p) :
    ∀ (fs : List (Fin r × ℕ)) (a : Loc n) (τ j : ℕ),
      (K.sys N).blockArr dep k a τ j fs = K.blockArr N dep k a τ j fs
  | [], _, _, _ => rfl
  | _ :: fs, _, _, j => blockArr_sys dep k fs _ _ (j + 1)

theorem blockArcs_sys (k : Fin p) :
    ∀ (fs : List (Fin r × ℕ)) (a : Loc n) (u : PNode r) (δ : ℤ) (j : ℕ),
      (K.sys N).blockArcs k a u δ j fs = K.blockArcs N k a u δ j fs
  | [], _, _, _, _ => rfl
  | _ :: fs, _, _, _, j => congrArg (_ :: ·) (blockArcs_sys k fs _ _ _ (j + 1))

theorem isTimetable_sys {dep : Fin r × ℕ → ℕ} :
    (K.sys N).IsTimetable dep ↔ K.IsTimetable N dep :=
  ⟨fun h => ⟨fun k => (blockOK_sys dep k _ _ _ _).mp (h.block k), h.thread⟩,
    fun h => ⟨fun k => (blockOK_sys dep k _ _ _ _).mpr (h.block k), h.thread⟩⟩

theorem arrival_sys (dep : Fin r × ℕ → ℕ) : (K.sys N).arrival dep = K.arrival N dep :=
  Finset.sup_congr rfl fun k _ => blockArr_sys dep k _ _ _ _

theorem makespan_sys : (K.sys N).makespan = K.makespan N :=
  le_antisymm
    (le_iInf (f := fun d : {dep // K.IsTimetable N dep} => (K.arrival N d.1 : WithTop ℕ))
      fun d => arrival_sys (N := N) d.1 ▸ (isTimetable_sys.mpr d.2).makespan_le)
    (le_iInf (f := fun d : {dep // (K.sys N).IsTimetable dep} =>
        ((K.sys N).arrival d.1 : WithTop ℕ))
      fun d => arrival_sys (N := N) d.1 ▸ (isTimetable_sys.mp d.2).makespan_le)

/-- The precedence graph of a configuration is that of its block system. -/
theorem arcs_sys : (K.sys N).arcs = K.arcs N := by
  simp only [BlockSys.arcs, arcs, blockArcs_sys]
  rfl

theorem lpTable_sys : (K.sys N).lpTable = K.lpTable N := by
  simp only [BlockSys.lpTable, lpTable, arcs_sys]

theorem makespanLP_sys : (K.sys N).makespanLP = K.makespanLP N := by
  simp only [BlockSys.makespanLP, makespanLP, arcs_sys, lpTable_sys]

/-- Every flight of a valid configuration is in a block. -/
theorem Valid.covered (hK : K.Valid) : (K.sys N).Covered := fun κ i hi => by
  obtain ⟨k, j, hj⟩ := hK.exists_getElem? ((K.mem_flights (f := (κ, i))).mpr hi)
  exact ⟨k, List.mem_of_getElem? hj⟩

/-! ### Timetables are the solutions -/

/-- **Timetables are the solutions of the precedence graph**: departures are a timetable with
every plane in `C_G` by `M` iff, with `0` at the source and `M` at the sink, they satisfy the
constraints of the arcs. -/
theorem feasible_pot_iff (dep : Fin r × ℕ → ℕ) (M : ℤ) :
    LongestPath.Feasible (K.arcs N) (pot dep M) ↔
      K.IsTimetable N dep ∧ ∀ k, (K.blockArr N dep k .ci 0 0 (K.block k) : ℤ) ≤ M := by
  rw [← arcs_sys, BlockSys.feasible_pot_iff, isTimetable_sys]
  simp only [blockArr_sys]
  rfl

/-- **A solution of the precedence graph of a valid configuration gives a timetable** with
every plane in `C_G` by the value of the sink. -/
theorem Valid.exists_isTimetable_of_feasible (hK : K.Valid) {x : PNode r → ℤ}
    (hx : LongestPath.Feasible (K.arcs N) x) (hs : x .src = 0) :
    ∃ dep, K.IsTimetable N dep ∧ ∀ k, (K.blockArr N dep k .ci 0 0 (K.block k) : ℤ) ≤ x .snk := by
  obtain ⟨dep, hdep, harr⟩ :=
    (hK.covered (N := N)).exists_isTimetable_of_feasible (arcs_sys (N := N) ▸ hx) hs
  exact ⟨dep, isTimetable_sys.mp hdep, fun k => blockArr_sys (N := N) dep k _ _ _ _ ▸ harr k⟩

/-! ### The computed makespan -/

/-- The table of a configuration with a timetable is closed. -/
theorem IsTimetable.closed_lpTable {dep : Fin r × ℕ → ℕ} (h : K.IsTimetable N dep) :
    Closed (K.arcs N) (K.lpTable N) :=
  lpTable_sys (K := K) (N := N) ▸ arcs_sys (K := K) (N := N) ▸
    (isTimetable_sys.mpr h).closed_lpTable

/-- **A valid configuration whose table is closed has a timetable** with every plane in `C_G` by
the value of the table at the sink. -/
theorem Valid.exists_isTimetable_of_closed (hK : K.Valid)
    (h : Closed (K.arcs N) (K.lpTable N)) : ∃ dep, K.IsTimetable N dep ∧
      ∀ k, (K.blockArr N dep k .ci 0 0 (K.block k) : ℤ) ≤ (K.lpTable N .snk).unbotD 0 := by
  rw [← arcs_sys, ← lpTable_sys] at h
  obtain ⟨dep, hdep, harr⟩ := (hK.covered (N := N)).exists_isTimetable_of_closed h
  refine ⟨dep, isTimetable_sys.mp hdep, fun k => ?_⟩
  rw [← blockArr_sys, ← lpTable_sys]
  exact harr k

/-- **A valid configuration has a timetable iff no closed walk of its precedence graph has a
positive weight.** -/
theorem Valid.exists_isTimetable_iff_noPosCycle (hK : K.Valid) :
    (∃ dep, K.IsTimetable N dep) ↔ NoPosCycle (K.arcs N) := by
  rw [← arcs_sys, ← (hK.covered (N := N)).exists_isTimetable_iff_noPosCycle]
  simp only [isTimetable_sys]

/-- A valid configuration has a timetable iff its table is closed, which is decidable. -/
theorem Valid.exists_isTimetable_iff_closed (hK : K.Valid) :
    (∃ dep, K.IsTimetable N dep) ↔ Closed (K.arcs N) (K.lpTable N) := by
  rw [← arcs_sys, ← lpTable_sys, ← (hK.covered (N := N)).exists_isTimetable_iff_closed]
  simp only [isTimetable_sys]

/-- **The makespan is a longest walk, computed.** The makespan of a valid configuration, the
least latest arrival over its timetables, is the value that the Bellman–Ford iteration gives:
the value of the closed table at the sink, and `⊤` if the table is not closed. -/
theorem Valid.makespan_eq_makespanLP (hK : K.Valid) : K.makespan N = K.makespanLP N := by
  rw [← makespan_sys, ← makespanLP_sys]
  exact (hK.covered (N := N)).makespan_eq_makespanLP

/-- **A finite makespan is the largest weight of a walk from the source to the sink** of the
precedence graph, for a valid configuration with at least one plane. -/
theorem Valid.isGreatest_weight_of_makespan_eq (hK : K.Valid) (hp : 0 < p) {M : ℕ}
    (h : K.makespan N = M) :
    IsGreatest {w | ∃ l, IsWalk (K.arcs N) .src l .snk ∧ weight l = w} (M : ℤ) := by
  rw [← makespan_sys] at h
  rw [← arcs_sys]
  exact (hK.covered (N := N)).isGreatest_weight_of_makespan_eq hp h

end ThreadConfig

end ZenoFront
