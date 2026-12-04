/-
Copyright (c) 2026 Hother. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ZenoFront.Symmetric.TriSegments

/-!
# Aligned instances and the hub triangles (T)

The hypotheses of the aligned form of Theorem 5.3 (`doc/theory/aligned-conjecture.md`, §0).

**(T), the hub triangles** (`Network.ATriHub2`): for all central cities `i`, `j`,
`d_j ≤ d_i + dc i j`, `d_i ≤ dc i j + d_j`, `d̄_j ≤ d̄_i + dc i j` and `d̄_i ≤ dc i j + d̄_j`.
These are the triangles of (AΔ) through either hub, so (AΔ) implies (T) (`Network.ATri.hub2`).
(T) says nothing on the triangles between three central cities, on `dc i j ≤ d_i + d_j`, or on
the symmetry of `dc`.

**Aligned** (`Network.Aligned`): no ordered pair of cities is *crossed*, where `x`, `y` are
crossed if `d_x < d_y` and `d̄_y < d̄_x`. Under (S) every instance is aligned
(`Network.aligned_of_sym`).

## Main results

* `ZenoFront.Network.Aligned`, `ZenoFront.Network.ATriHub2`: the two hypotheses.
* `ZenoFront.Network.ATri.hub2`: (AΔ) implies (T).
* `ZenoFront.Network.aligned_of_sym`: under (S), every instance is aligned.
* `ZenoFront.Network.aligned_iff_no_crossed`: aligned means that no pair of cities is crossed.
* `ZenoFront.Network.hubDur`: the duration of the flight between a hub and a city.
-/

@[expose] public section

namespace ZenoFront

variable {n : ℕ}

/-- **(Al)**: no pair of cities is crossed. For all cities `x`, `y`: `d̄_x ≤ d̄_y` or
`d_y ≤ d_x`. -/
def Network.Aligned (N : Network n) : Prop := ∀ x y, N.dbar x ≤ N.dbar y ∨ N.d y ≤ N.d x

/-- **(T)**: the triangles of (AΔ) through either hub. -/
def Network.ATriHub2 (N : Network n) : Prop :=
  N.ATriHub ∧ ∀ i j, N.dbar j ≤ N.dbar i + N.dc i j ∧ N.dbar i ≤ N.dc i j + N.dbar j

/-- (AΔ) implies (T). -/
theorem Network.ATri.hub2 {N : Network n} (h : N.ATri) : N.ATriHub2 :=
  ⟨h.hub, fun i j =>
    ⟨h .cg (.city i) (.city j) (by simp) _ _ _ rfl rfl rfl,
      h (.city i) (.city j) .cg (by simp) _ _ _ rfl rfl rfl⟩⟩

/-- Under (S), every instance is aligned. -/
theorem Network.aligned_of_sym {N : Network n} (hS : N.dbar = N.d) : N.Aligned := fun x y => by
  rw [hS]
  exact le_total _ _

/-- An instance is aligned iff no pair of cities is crossed. -/
theorem Network.aligned_iff_no_crossed {N : Network n} :
    N.Aligned ↔ ¬ ∃ x y, N.d x < N.d y ∧ N.dbar y < N.dbar x := by
  constructor
  · rintro h ⟨x, y, h₁, h₂⟩
    rcases h x y with h' | h' <;> omega
  · intro h x y
    by_contra hc
    exact h ⟨x, y, by omega, by omega⟩

/-- Under (S), (T) is the triangles through one hub. -/
theorem Network.ATriHub.hub2 {N : Network n} (hS : N.dbar = N.d) (h : N.ATriHub) : N.ATriHub2 :=
  ⟨h, fun i j => by rw [hS]; exact h i j⟩

/-- The duration of the flight between a hub and a city: `d` at `C_I`, `d̄` at `C_G`. -/
def Network.hubDur (N : Network n) (h : Loc n) (x : Fin n) : ℕ :=
  if h.isCI then N.d x else N.dbar x

@[simp] theorem Network.hubDur_ci (N : Network n) (x : Fin n) : N.hubDur .ci x = N.d x := rfl

@[simp] theorem Network.hubDur_cg (N : Network n) (x : Fin n) : N.hubDur .cg x = N.dbar x := rfl

end ZenoFront
