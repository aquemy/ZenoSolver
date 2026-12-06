/-
Copyright (c) 2026 Hother. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ZenoFront.Threads.ConfigPax
public import ZenoFront.Threads.Extract
public import ZenoFront.Scheduled.NSFront

/-!
# The front for `t = p + r` is that of the thread configurations

Theorem 5.24 and Corollary 5.25 of the note (Theorem 3.2 and Corollary 3.3 of
`doc/theory/thread-configurations.md`), for `p` planes and `p + r` passengers, on the plans of the
note (`Feasible`, `achievable`).

## Main results

* `ZenoFront.threadPoints_subset_achievable`: **Theorem 5.24(a) (thread paper: 3.2(a))**, on points.
  The point of a valid thread configuration with a timetable is the point of a feasible plan, for
  every central table.
* `ZenoFront.Feasible.exists_threadConfig`: **Theorem 5.24(b) (thread paper: 3.2(b))**. Under (AΔ),
  with flights between different locations that last at least `1`, every feasible plan is weakly
  dominated by a valid thread configuration with a timetable, whose landings are among the plan's.
* `ZenoFront.minimal_achievable_iff_threadPoints`,
  `ZenoFront.isParetoFront_achievable_iff_threadPoints`: **Corollary 5.25 (thread paper: 3.3)**. The
  front is the Pareto set of the thread configurations.
* `ZenoFront.minimal_achievable_iff_threadMakespanPoints`: the same with the makespans of the
  configurations, the least arrivals over their timetables.
* `ZenoFront.achievable_le_iff_threadPoints`: `F(M)` is the least cost of a thread configuration
  with a timetable of latest arrival at most `M`.
* The same results with the suffix `_of_wayShortest`: under the hypothesis that the proof of
  Theorem 5.24(b) (thread paper: 3.2(b)) uses, `Network.WayShortest`, in place of (AΔ), which
  implies it.
* The same results with the suffix `_of_zeroAcyclic`: flights of duration `0` between different
  locations are allowed if they form no closed walk (`Network.ZeroAcyclic`); the statements
  above are their corollaries.
-/

@[expose] public section

namespace ZenoFront

variable {n p r : ℕ}

/-- **Theorem 5.24(a) (thread paper: 3.2(a)), on points.** Every point (cost, latest arrival) of a
valid thread configuration with a timetable is the point of a feasible plan with `p` planes and
`p + r` passengers. The central table is arbitrary. -/
theorem threadPoints_subset_achievable (N : Network n) (c : Fin n → ℕ) :
    threadPoints N c p r ⊆ achievable N c (p + r) p := by
  rintro _ ⟨K, hK, dep, hdep, rfl⟩
  obtain ⟨P, hP, hland, hmk⟩ := ThreadConfig.exists_plan hK hdep
  exact ⟨P, hP, by rw [planCost_eq_cost_planLandings, hland, hmk, ThreadConfig.cost]⟩

/-- **Theorem 5.24(b) (thread paper: 3.2(b)) under the hypothesis that its proof uses.** If every
way of a thread configuration is a shortest route (`Network.WayShortest`, which (AΔ) implies) and
the flights of duration `0` between different locations form no closed walk, every feasible plan
with `p` planes and `p + r` passengers gives a valid thread configuration with a timetable whose
planes are in `C_G` by the makespan of the plan and whose central landings form a sub-multiset of
those of the plan. -/
theorem Feasible.exists_threadConfig_of_wayShortest {N : Network n} (hW : N.WayShortest)
    (hZ : N.ZeroAcyclic) {P : Plan n (p + r) p} (hP : Feasible N P) :
    ∃ K : ThreadConfig n p r, K.Valid ∧ ∃ dep, K.IsTimetable N dep ∧
      K.arrival N dep ≤ planMakespan P ∧ K.landings ≤ planLandings P := by
  obtain ⟨hP', hnl, hmk, hland⟩ := hP.dropLoops
  obtain ⟨S, hS, hSland⟩ := hP'.exists_threadSys hZ hnl
  obtain ⟨S', hS', hN, hland'⟩ := ThreadSys.OK.exists_normal _ _ _ S rfl rfl rfl hS
  obtain ⟨K, hK, dep, hdep, harr, hKland⟩ := hS'.exists_threadConfig hW (hS'.flown_spec hN)
  exact ⟨K, hK, dep, hdep, harr.trans hmk, hKland.trans (hland'.trans (hSland ▸ hland))⟩

/-- **Theorem 5.24(b) (thread paper: 3.2(b)) with flights of duration `0`.** Under (AΔ), if the
flights of duration `0` between different locations form no closed walk (`Network.ZeroAcyclic`),
every feasible plan with `p` planes and `p + r` passengers gives a valid thread configuration with a
timetable whose planes are in `C_G` by the makespan of the plan and whose central landings form a
sub-multiset of those of the plan. -/
theorem Feasible.exists_threadConfig_of_zeroAcyclic {N : Network n} (hA : N.ATri)
    (hZ : N.ZeroAcyclic) {P : Plan n (p + r) p} (hP : Feasible N P) :
    ∃ K : ThreadConfig n p r, K.Valid ∧ ∃ dep, K.IsTimetable N dep ∧
      K.arrival N dep ≤ planMakespan P ∧ K.landings ≤ planLandings P :=
  hP.exists_threadConfig_of_wayShortest hA.wayShortest hZ

/-- **Theorem 5.24(b) (thread paper: 3.2(b)) (every plan is dominated by a thread configuration).**
Under (AΔ), if every flight between two different locations lasts at least `1`, every feasible plan
with `p` planes and `p + r` passengers gives a valid thread configuration with a timetable whose
planes are in `C_G` by the makespan of the plan and whose central landings form a sub-multiset of
those of the plan. -/
theorem Feasible.exists_threadConfig {N : Network n} (hA : N.ATri) (hpos : N.Positive)
    {P : Plan n (p + r) p} (hP : Feasible N P) :
    ∃ K : ThreadConfig n p r, K.Valid ∧ ∃ dep, K.IsTimetable N dep ∧
      K.arrival N dep ≤ planMakespan P ∧ K.landings ≤ planLandings P :=
  hP.exists_threadConfig_of_zeroAcyclic hA hpos.zeroAcyclic

/-- **Theorem 5.24(b) (thread paper: 3.2(b)) under `Network.WayShortest`, on points.** -/
theorem achievable_dominated_threadPoints_of_wayShortest {N : Network n} (hW : N.WayShortest)
    (hZ : N.ZeroAcyclic)
    (c : Fin n → ℕ) : ∀ y ∈ achievable N c (p + r) p, ∃ x ∈ threadPoints N c p r, x ≤ y := by
  rintro _ ⟨P, hP, rfl⟩
  obtain ⟨K, hK, dep, hdep, harr, hland⟩ := hP.exists_threadConfig_of_wayShortest hW hZ
  exact ⟨_, ⟨K, hK, dep, hdep, rfl⟩,
    Prod.le_def.mpr ⟨cost_le_planCost_of_le_planLandings hland c, harr⟩⟩

/-- **Theorem 5.24(b) (thread paper: 3.2(b)) with flights of duration `0`, on points.** Under (AΔ)
and `Network.ZeroAcyclic`, the point of every feasible plan with `p` planes and `p + r` passengers
is weakly dominated by the point of a thread configuration with a timetable. -/
theorem achievable_dominated_threadPoints_of_zeroAcyclic {N : Network n} (hA : N.ATri)
    (hZ : N.ZeroAcyclic)
    (c : Fin n → ℕ) : ∀ y ∈ achievable N c (p + r) p, ∃ x ∈ threadPoints N c p r, x ≤ y :=
  achievable_dominated_threadPoints_of_wayShortest hA.wayShortest hZ c

/-- **Theorem 5.24(b) (thread paper: 3.2(b)), on points.** Under (AΔ), with flights between
different locations that last at least `1`, the point of every feasible plan with `p` planes and
`p + r` passengers is weakly dominated by the point of a thread configuration with a timetable. -/
theorem achievable_dominated_threadPoints {N : Network n} (hA : N.ATri) (hpos : N.Positive)
    (c : Fin n → ℕ) : ∀ y ∈ achievable N c (p + r) p, ∃ x ∈ threadPoints N c p r, x ≤ y :=
  achievable_dominated_threadPoints_of_zeroAcyclic hA hpos.zeroAcyclic c

/-- **Corollary 5.25 (thread paper: 3.3) under `Network.WayShortest`**: the minimal (cost, makespan)
points of the feasible plans with `p` planes and `p + r` passengers are the minimal points of the
thread configurations with `r` routes. -/
theorem minimal_achievable_iff_threadPoints_of_wayShortest {N : Network n} (hW : N.WayShortest)
    (hZ : N.ZeroAcyclic)
    (c : Fin n → ℕ) (x : ℕ × ℕ) :
    Minimal (· ∈ achievable N c (p + r) p) x ↔ Minimal (· ∈ threadPoints N c p r) x :=
  (minimal_iff_of_subset_of_dominated (threadPoints_subset_achievable N c)
    (achievable_dominated_threadPoints_of_wayShortest hW hZ c) x).symm

/-- **Corollary 5.25 (thread paper: 3.3) with flights of duration `0`.** Under (AΔ) and
`Network.ZeroAcyclic`, the minimal (cost, makespan) points of the feasible plans with `p` planes and
`p + r` passengers are the minimal points of the thread configurations with `r` routes. -/
theorem minimal_achievable_iff_threadPoints_of_zeroAcyclic {N : Network n} (hA : N.ATri)
    (hZ : N.ZeroAcyclic)
    (c : Fin n → ℕ) (x : ℕ × ℕ) :
    Minimal (· ∈ achievable N c (p + r) p) x ↔ Minimal (· ∈ threadPoints N c p r) x :=
  minimal_achievable_iff_threadPoints_of_wayShortest hA.wayShortest hZ c x

/-- **Corollary 5.25 (thread paper: 3.3) (the front for `t = p + r`).** Under (AΔ), with flights
between different locations that last at least `1`, the minimal (cost, makespan) points of the
feasible plans with `p` planes and `p + r` passengers are the minimal points of the thread
configurations with `r` routes. For `r = 1` this is Theorem 7.7 of the guarantees paper. -/
theorem minimal_achievable_iff_threadPoints {N : Network n} (hA : N.ATri) (hpos : N.Positive)
    (c : Fin n → ℕ) (x : ℕ × ℕ) :
    Minimal (· ∈ achievable N c (p + r) p) x ↔ Minimal (· ∈ threadPoints N c p r) x :=
  minimal_achievable_iff_threadPoints_of_zeroAcyclic hA hpos.zeroAcyclic c x

/-- **Corollary 5.25 (thread paper: 3.3) under `Network.WayShortest`, Pareto-front form.** -/
theorem isParetoFront_achievable_iff_threadPoints_of_wayShortest {N : Network n}
    (hW : N.WayShortest)
    (hZ : N.ZeroAcyclic) (c : Fin n → ℕ) (F : List (ℕ × ℕ)) :
    IsParetoFront (achievable N c (p + r) p) F ↔ IsParetoFront (threadPoints N c p r) F :=
  (isParetoFront_iff_of_subset_of_dominated (threadPoints_subset_achievable N c)
    (achievable_dominated_threadPoints_of_wayShortest hW hZ c) F).symm

/-- **Corollary 5.25 (thread paper: 3.3) with flights of duration `0`, Pareto-front form.** Under
(AΔ) and `Network.ZeroAcyclic`, a list of points is the Pareto front of the feasible plans with `p`
planes and `p + r` passengers iff it is the Pareto front of the thread configurations. -/
theorem isParetoFront_achievable_iff_threadPoints_of_zeroAcyclic {N : Network n} (hA : N.ATri)
    (hZ : N.ZeroAcyclic) (c : Fin n → ℕ) (F : List (ℕ × ℕ)) :
    IsParetoFront (achievable N c (p + r) p) F ↔ IsParetoFront (threadPoints N c p r) F :=
  isParetoFront_achievable_iff_threadPoints_of_wayShortest hA.wayShortest hZ c F

/-- **Corollary 5.25 (thread paper: 3.3), Pareto-front form.** A list of points is the Pareto front
of the feasible plans with `p` planes and `p + r` passengers iff it is the Pareto front of the
thread configurations. -/
theorem isParetoFront_achievable_iff_threadPoints {N : Network n} (hA : N.ATri)
    (hpos : N.Positive) (c : Fin n → ℕ) (F : List (ℕ × ℕ)) :
    IsParetoFront (achievable N c (p + r) p) F ↔ IsParetoFront (threadPoints N c p r) F :=
  isParetoFront_achievable_iff_threadPoints_of_zeroAcyclic hA hpos.zeroAcyclic c F

/-- **Corollary 5.25 (thread paper: 3.3) under `Network.WayShortest`, as a
function of the level.** -/
theorem achievable_le_iff_threadPoints_of_wayShortest {N : Network n} (hW : N.WayShortest)
    (hZ : N.ZeroAcyclic)
    (c : Fin n → ℕ) (y : ℕ × ℕ) :
    (∃ x ∈ achievable N c (p + r) p, x ≤ y) ↔ ∃ x ∈ threadPoints N c p r, x ≤ y :=
  ⟨fun ⟨x, hx, hxy⟩ =>
      let ⟨x', hx', hle⟩ := achievable_dominated_threadPoints_of_wayShortest hW hZ c x hx
      ⟨x', hx', hle.trans hxy⟩,
    fun ⟨x, hx, hxy⟩ => ⟨x, threadPoints_subset_achievable N c hx, hxy⟩⟩

/-- **Corollary 5.25 (thread paper: 3.3) with flights of duration `0`, as a function of the level.**
Under (AΔ) and `Network.ZeroAcyclic`, some feasible plan has cost at most `C` and makespan at most
`M` iff some thread configuration has cost at most `C` and a timetable of latest arrival at most
`M`. -/
theorem achievable_le_iff_threadPoints_of_zeroAcyclic {N : Network n} (hA : N.ATri)
    (hZ : N.ZeroAcyclic)
    (c : Fin n → ℕ) (y : ℕ × ℕ) :
    (∃ x ∈ achievable N c (p + r) p, x ≤ y) ↔ ∃ x ∈ threadPoints N c p r, x ≤ y :=
  achievable_le_iff_threadPoints_of_wayShortest hA.wayShortest hZ c y

/-- **Corollary 5.25 (thread paper: 3.3), as a function of the level.** Some feasible plan has cost
at most `C` and makespan at most `M` iff some thread configuration has cost at most `C` and a
timetable of latest arrival at most `M`: `F(M)` is the least cost of a thread configuration of
makespan at most `M`. -/
theorem achievable_le_iff_threadPoints {N : Network n} (hA : N.ATri) (hpos : N.Positive)
    (c : Fin n → ℕ) (y : ℕ × ℕ) :
    (∃ x ∈ achievable N c (p + r) p, x ≤ y) ↔ ∃ x ∈ threadPoints N c p r, x ≤ y :=
  achievable_le_iff_threadPoints_of_zeroAcyclic hA hpos.zeroAcyclic c y

/-- The points (cost, makespan) of the valid thread configurations that have a timetable. -/
def threadMakespanPoints (N : Network n) (c : Fin n → ℕ) (p r : ℕ) : Set (ℕ × ℕ) :=
  {x | ∃ K : ThreadConfig n p r, K.Valid ∧ K.makespan N = (x.2 : WithTop ℕ) ∧ K.cost c = x.1}

theorem threadMakespanPoints_subset (N : Network n) (c : Fin n → ℕ) :
    threadMakespanPoints N c p r ⊆ threadPoints N c p r := by
  rintro ⟨C, M⟩ ⟨K, hK, hM, hC⟩
  obtain ⟨dep, hdep, harr⟩ := K.exists_isTimetable_of_makespan_eq hM
  exact ⟨K, hK, dep, hdep, by rw [hC, harr]⟩

theorem threadPoints_dominated (N : Network n) (c : Fin n → ℕ) :
    ∀ y ∈ threadPoints N c p r, ∃ x ∈ threadMakespanPoints N c p r, x ≤ y := by
  rintro _ ⟨K, hK, dep, hdep, rfl⟩
  have hle := hdep.makespan_le
  obtain ⟨M, hM⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top hle)
  refine ⟨(K.cost c, M), ⟨K, hK, hM.symm, rfl⟩, Prod.le_def.mpr ⟨le_rfl, ?_⟩⟩
  rw [← hM] at hle
  exact WithTop.coe_le_coe.mp hle

/-- **Corollary 5.25 (thread paper: 3.3) under `Network.WayShortest`, with the makespans of the
configurations.** -/
theorem minimal_achievable_iff_threadMakespanPoints_of_wayShortest {N : Network n}
    (hW : N.WayShortest)
    (hZ : N.ZeroAcyclic) (c : Fin n → ℕ) (x : ℕ × ℕ) :
    Minimal (· ∈ achievable N c (p + r) p) x ↔ Minimal (· ∈ threadMakespanPoints N c p r) x :=
  (minimal_achievable_iff_threadPoints_of_wayShortest hW hZ c x).trans
    (minimal_iff_of_subset_of_dominated (threadMakespanPoints_subset N c)
      (threadPoints_dominated N c) x).symm

/-- **Corollary 5.25 (thread paper: 3.3) with flights of duration `0`, with the makespans of the
configurations.** Under (AΔ) and `Network.ZeroAcyclic`, the front for `p` planes and `p + r`
passengers is the set of the minimal points (cost, makespan) of the valid thread configurations. -/
theorem minimal_achievable_iff_threadMakespanPoints_of_zeroAcyclic {N : Network n} (hA : N.ATri)
    (hZ : N.ZeroAcyclic) (c : Fin n → ℕ) (x : ℕ × ℕ) :
    Minimal (· ∈ achievable N c (p + r) p) x ↔ Minimal (· ∈ threadMakespanPoints N c p r) x :=
  minimal_achievable_iff_threadMakespanPoints_of_wayShortest hA.wayShortest hZ c x

/-- **Corollary 5.25 (thread paper: 3.3), with the makespans of the configurations.** Under (AΔ),
with flights between different locations that last at least `1`, the front for `p` planes and
`p + r` passengers is the set of the minimal points (cost, makespan) of the valid thread
configurations, the makespan of a configuration being the least latest arrival
over its timetables. -/
theorem minimal_achievable_iff_threadMakespanPoints {N : Network n} (hA : N.ATri)
    (hpos : N.Positive) (c : Fin n → ℕ) (x : ℕ × ℕ) :
    Minimal (· ∈ achievable N c (p + r) p) x ↔ Minimal (· ∈ threadMakespanPoints N c p r) x :=
  minimal_achievable_iff_threadMakespanPoints_of_zeroAcyclic hA hpos.zeroAcyclic c x

end ZenoFront
