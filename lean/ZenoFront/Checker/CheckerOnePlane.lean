/-
Copyright (c) 2026 Hother. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ZenoFront.Checker.CheckerV2
public import ZenoFront.NoHandover.NoHandover

/-!
# The v2 checker on one-plane certificates (Theorem 8.11)

With one plane no passenger changes plane, so under the hub triangles through `C_I` (H),
whatever `d̄`, every feasible plan gives an odd multiset of `2t − 1` of its landings whose
crossing weight `Σ (d_x + d̄_x)` is at most its makespan (Theorem 5.17, converse; Corollary 5.18:
`Feasible.exists_oddPartition_hub`, `noHandover_of_one`). The cheapest multiset of `2t − 1`
landings of crossing weight at most `T` is therefore a lower bound on the cost of every plan of
makespan at most `T`: it is the entry `G[2t − 1][T]` of the one-plane table for the weight
`w = d + d̄`, the function `E_odd` of the verified solver `solveFrontNH` for one plane.

Format v2 names this bound `odd`, for the fastest point and for the gaps, and the assumption `H`.
`Cert2.check` gives the kind `odd` no bound. This file defines the checker of the certificates
that use it, `Cert2.checkOdd`, and proves it sound.

`checkOdd` accepts a certificate when

* its header passes (`Cert2.headerOK`), it has **one plane**, which is tested, and it lists `H`;
* its points are strictly monotone, every plan is feasible with its point's cost and makespan
  (obligation 1), and the last cost is `s · c_min` (obligation 4), as for `Cert2.check`;
* its `fastest` kind is `odd` and the bound below the first point is infinite, or the first
  makespan is `0` (obligation 2);
* every gap has the kind `odd` and its bound is at least the cost of the point before
  (obligation 3). A gap of another kind gets the bound `0`, which is below that cost.

The bound below a point of makespan `M` is read at level `⌊(M − 1)/g⌋` of the one-plane table for
the weights `(d + d̄)/g`, `g` the gcd of the crossing weights.

## Main results

* `ZenoFront.Cert2.checkOdd`: the checker of one-plane certificates.
* `ZenoFront.Cert2.oddBound_le`: the `odd` bound is a lower bound on the cost of every feasible
  plan faster than the gap's upper point, on every network where every feasible plan gives an odd
  partition.
* `ZenoFront.Cert2.checkOdd_sound` (**Theorem 8.11**): if `checkOdd` accepts, the listed points
  are exactly the Pareto front of every feasible plan, for every central table that satisfies the
  hub triangles through `C_I` (H), whatever `d̄`, aligned or crossed.
* `ZenoFront.Cert2.checkOdd_sound_hub2`, `ZenoFront.Cert2.checkOdd_sound_ATri`: in particular for
  every table that satisfies (T), and for every table that satisfies (AΔ).
* `ZenoFront.Cert2.checkOdd_sound_A1NS`: and for every table that satisfies (A1-NS).
* `ZenoFront.Cert2.one_of_checkOdd`, `ZenoFront.Cert2.hub_of_checkOdd`: an accepted certificate
  has one plane and lists `H`.
* `ZenoFront.Cert2.checkOdd_eq_false_of_two_planes`: a certificate with two planes or more is
  rejected.
-/

@[expose] public section

namespace ZenoFront

/-- With `p = 1`, no passenger changes plane. -/
theorem noHandover_of_eq_one {n t p : ℕ} (hp : p = 1) (P : Plan n t p) : NoHandover P := by
  subst hp
  exact noHandover_of_one P

namespace Cert2

variable (C : Cert2)

/-- The crossing weight of a city, `w_x = d_x + d̄_x`. -/
def wcross (i : Fin C.n) : ℕ := C.d i + C.dbar i

/-- Whether the certificate lists `H`, the hub triangles through `C_I`: `d_c(i, j) ≥ |d_i − d_j|`
for every central flight (`Network.ATriHub`). It is an assumption on the central table, which the
certificate does not contain. The `odd` bound is given only then. -/
def hubAssumed : Bool := C.assumptions.contains "H"

/-- The `odd` bound below a point of makespan `M`: level `⌊(M − 1)/g⌋`, read from `table`. For
one plane it is the entry `G[s][⌊(M − 1)/g⌋]` of the table. -/
def oddWith (scale Tmax : ℕ) (table : Array (Array (WithTop ℕ))) (M : ℕ) : WithTop ℕ :=
  relaxedBoundAt C.p C.s Tmax table ((M - 1) / scale)

/-- The bound a one-plane certificate gives to a kind: `b` for `odd`, `0` (no bound) for the
others. -/
def oddKindBound (b : ℕ → WithTop ℕ) : Kind2 → ℕ → WithTop ℕ
  | .odd => b
  | _ => fun _ => 0

/-- Obligation 2 of a one-plane certificate: the `fastest` kind is `odd` and the bound below the
first point is infinite, or the first makespan is `0`. -/
def fastestOddOK (b : ℕ → WithTop ℕ) : Bool :=
  match C.front.head? with
  | none => false
  | some x => decide (x.2 = 0) || (decide (C.fastest = .odd) && decide (b x.2 = ⊤))

/-- Obligations 2 and 3 of a one-plane certificate, with the scale, the top level and the
one-plane table for the crossing weights computed once. -/
def oddBoundsCheck : Bool :=
  let scale := durationScale C.wcross
  let Tmax := C.maxLevel scale
  let wArr := Array.ofFn (n := C.n) fun i => C.wcross i / scale
  let b := C.oddWith scale Tmax (oneplaneTable (fun i => wArr.getD i 0) C.c Tmax C.s)
  C.fastestOddOK b && gapsOK (oddKindBound b) C.front C.gaps

/-- The `odd` bound of the checker, as specified. -/
def oddBound : ℕ → WithTop ℕ :=
  C.oddWith (durationScale C.wcross) (C.maxLevel (durationScale C.wcross))
    (oneplaneTable (scaledDurations C.wcross) C.c (C.maxLevel (durationScale C.wcross)) C.s)

theorem oddBoundsCheck_eq : C.oddBoundsCheck =
    (C.fastestOddOK C.oddBound && gapsOK (oddKindBound C.oddBound) C.front C.gaps) := by
  have hwS : (fun i : Fin C.n => (Array.ofFn (n := C.n) fun i =>
      C.wcross i / durationScale C.wcross).getD i 0) = scaledDurations C.wcross := by
    funext i
    simp [Array.getD_eq_getD_getElem?, scaledDurations]
  simp only [oddBoundsCheck]
  rw [hwS]
  rfl

/-- **The checker of one-plane certificates.** -/
def checkOdd : Bool :=
  C.headerOK && decide (C.p = 1) && C.hubAssumed && strictlyMonotone C.front && C.plansOK &&
    C.lastOK && C.oddBoundsCheck

/-- An accepted one-plane certificate has one plane: the checker tests it. -/
theorem one_of_checkOdd (h : C.checkOdd = true) : C.p = 1 := by
  simp only [checkOdd, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.1.1.2

/-- An accepted one-plane certificate lists `H`. -/
theorem hub_of_checkOdd (h : C.checkOdd = true) : C.assumptions.contains "H" = true := by
  simp only [checkOdd, Bool.and_eq_true, hubAssumed] at h
  exact h.1.1.1.1.2

/-- A certificate with two planes or more is rejected. -/
theorem checkOdd_eq_false_of_two_planes (hp : 2 ≤ C.p) : C.checkOdd = false := by
  by_contra h
  have := C.one_of_checkOdd (Bool.not_eq_false _ ▸ h)
  omega

/-- **The `odd` bound is a lower bound** on every network where every feasible plan gives an odd
partition of `2t − p` of its landings with crossing weights at most its makespan: a feasible
plan with makespan below `M` costs at least the bound at the level of `M`. -/
theorem oddBound_le {dc : Fin C.n → Fin C.n → ℕ} {P : Plan C.n C.t C.p}
    (hX : ∃ X : Groups C.n C.p, (∀ k, Odd (X k).card) ∧ size X = 2 * C.t - C.p ∧
      landings X ≤ planLandings P ∧ ∀ k, load (C.network dc).wcross (X k) ≤ planMakespan P)
    {M : ℕ} (hM : planMakespan P < M) : C.oddBound M ≤ (planCost C.c P : WithTop ℕ) := by
  obtain ⟨X, hodd, hsize, hland, hload⟩ := hX
  refine (relaxedBoundAt_le_totalCost (scaledDurations C.wcross) C.c X (fun k => (hodd k).pos)
    hsize fun k => ?_).trans (WithTop.coe_le_coe.mpr ?_)
  · apply load_scaled_le_of_load_le
    have : load C.wcross (X k) ≤ planMakespan P := hload k
    omega
  · rw [totalCost_eq_cost_landings, planCost_eq_cost_planLandings]
    exact cost_mono C.c hland

/-- **Soundness of the checker of one-plane certificates, in terms of what its bound uses of the
central table.** If `checkOdd` accepts a certificate, its points are exactly the Pareto front of
every feasible plan, for every table `dc` of central flight durations under which every feasible
plan gives an odd partition of `2t − p` of its landings with crossing weights at most its
makespan. -/
theorem checkOdd_sound_of_oddPartition (h : C.checkOdd = true) (dc : Fin C.n → Fin C.n → ℕ)
    (hX : ∀ P : Plan C.n C.t C.p, Feasible (C.network dc) P →
      ∃ X : Groups C.n C.p, (∀ k, Odd (X k).card) ∧ size X = 2 * C.t - C.p ∧
        landings X ≤ planLandings P ∧ ∀ k, load (C.network dc).wcross (X k) ≤ planMakespan P) :
    IsParetoFront (achievable (C.network dc) C.c C.t C.p) C.front := by
  simp only [checkOdd, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hhead, -⟩, -⟩, hmono⟩, hplans⟩, hlast⟩, hbounds⟩ := h
  rw [oddBoundsCheck_eq, Bool.and_eq_true] at hbounds
  obtain ⟨hfast, hgaps⟩ := hbounds
  simp only [headerOK, Bool.and_eq_true, decide_eq_true_eq] at hhead
  obtain ⟨⟨⟨⟨-, -⟩, hpt⟩, -⟩, -⟩ := hhead
  simp only [plansOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hplans
  refine ⟨fun x hx => ?_, fun y hy => ?_, ?_⟩
  · -- 1. Every point is achieved by its plan.
    obtain ⟨P, hPx⟩ := exists_mem_zip_of_mem hplans.1 hx
    obtain ⟨⟨hok, hcost⟩, hmk⟩ := hplans.2 _ hPx
    exact ⟨P, planOK_feasible dc hok, Prod.ext hcost hmk⟩
  · -- 2–4. Every feasible plan is weakly dominated.
    obtain ⟨P, hP, rfl⟩ := hy
    refine exists_le_of_gapsOK (oddKindBound C.oddBound) _ C.front C.gaps
      (fun g _ M hM => ?_) hgaps (fun x hx => ?_) (fun x hx => ?_)
    · cases g with
      | odd => exact C.oddBound_le (hX P hP) hM
      | _ => exact bot_le
    · rw [Option.mem_def] at hx
      simp only [fastestOddOK, hx, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hfast
      rcases hfast with h0 | ⟨-, htop⟩
      · rw [h0]
        exact Nat.zero_le _
      · by_contra hlt
        push Not at hlt
        have := C.oddBound_le (hX P hP) hlt
        rw [htop] at this
        exact absurd this (by simp)
    · simp only [lastOK] at hlast
      rw [Option.mem_def] at hx
      rw [hx] at hlast
      simp only [decide_eq_true_eq] at hlast
      rw [hlast]
      exact hP.minOf_le_cost_emin C.c hpt
  · -- The points are pairwise incomparable.
    refine (pairwise_of_strictlyMonotone hmono).imp fun {a b} hab => ⟨fun hle => ?_, fun hle => ?_⟩
    · exact absurd (Prod.le_def.mp hle).1 (not_le.mpr hab.2)
    · exact absurd (Prod.le_def.mp hle).2 (not_le.mpr hab.1)

/-- An accepted one-plane certificate has `p ≤ t`. -/
theorem le_of_checkOdd (h : C.checkOdd = true) : C.p ≤ C.t := by
  simp only [checkOdd, headerOK, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.1.1.1.1.1.2

/-- **Theorem 8.11 (v2 checker, one-plane certificates).** If `checkOdd` accepts a certificate,
its points are exactly the Pareto front of every feasible plan, for every table `dc` of central
flight durations that satisfies the hub triangles through `C_I` (H), the assumption `H` states,
whatever `d̄`: aligned or crossed durations, with or without (A1-NS). The checker has tested that
there is one plane, so no passenger changes plane, and the converse of Theorem 5.17 gives the odd
multiset behind the bound (Corollary 5.18). -/
theorem checkOdd_sound (h : C.checkOdd = true) (dc : Fin C.n → Fin C.n → ℕ)
    (hH : (C.network dc).ATriHub) :
    IsParetoFront (achievable (C.network dc) C.c C.t C.p) C.front :=
  C.checkOdd_sound_of_oddPartition h dc fun P hP =>
    hP.exists_oddPartition_hub hH (noHandover_of_eq_one (C.one_of_checkOdd h) P)
      (C.le_of_checkOdd h)

/-- **Theorem 8.11 under (T)**, which contains the hub triangles through `C_I`. -/
theorem checkOdd_sound_hub2 (h : C.checkOdd = true) (dc : Fin C.n → Fin C.n → ℕ)
    (hT : (C.network dc).ATriHub2) :
    IsParetoFront (achievable (C.network dc) C.c C.t C.p) C.front :=
  C.checkOdd_sound h dc hT.hub

/-- **Theorem 8.11 under (AΔ)**, which implies (T). -/
theorem checkOdd_sound_ATri (h : C.checkOdd = true) (dc : Fin C.n → Fin C.n → ℕ)
    (hT : (C.network dc).ATri) :
    IsParetoFront (achievable (C.network dc) C.c C.t C.p) C.front :=
  C.checkOdd_sound_hub2 h dc hT.hub2

/-- **Theorem 8.11 under (A1-NS)**: the converse of Theorem 5.17 holds under (A1-NS) as well. -/
theorem checkOdd_sound_A1NS (h : C.checkOdd = true) (dc : Fin C.n → Fin C.n → ℕ)
    (hA : (C.network dc).A1NS) :
    IsParetoFront (achievable (C.network dc) C.c C.t C.p) C.front :=
  C.checkOdd_sound_of_oddPartition h dc fun P hP =>
    hP.exists_oddPartition_A1NS hA (noHandover_of_eq_one (C.one_of_checkOdd h) P)
      (C.le_of_checkOdd h)

/-- **Theorem 8.11, minimal-elements form.** -/
theorem checkOdd_sound_minimal (h : C.checkOdd = true) (dc : Fin C.n → Fin C.n → ℕ)
    (hH : (C.network dc).ATriHub) (x : ℕ × ℕ) :
    x ∈ C.front ↔ Minimal (· ∈ achievable (C.network dc) C.c C.t C.p) x :=
  (C.checkOdd_sound h dc hH).mem_iff_minimal x

end Cert2

end ZenoFront
