/-
Copyright (c) 2026 Hother. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ZenoFront.Model.Plan
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Group.Nat
public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.Lattice.Nat

/-!
# Pareto fronts

The (cost, makespan) pairs of the feasible plans of an instance (`achievable`), what it means for a
list to be the Pareto front of a set (`IsParetoFront`), and the two closed-form quantities that
the first and the last point of a front are compared with (`minOf`, `exists_ceil_le_card`). The
theory and the checkers both state their results with these definitions.

## Main results

* `ZenoFront.achievable`: the (cost, makespan) pairs of the feasible plans.
* `ZenoFront.IsParetoFront`, `ZenoFront.IsParetoFront.mem_iff_minimal`: a Pareto front lists exactly
  the minimal elements.
* `ZenoFront.minOf`, `ZenoFront.card_mul_minOf_le_sum`, `ZenoFront.exists_ceil_le_card`: the least
  value of a function on `Fin n`, and the counting facts behind obligations 2 and 4 of the
  certificate format.
-/

@[expose] public section

namespace ZenoFront

open Finset

variable {n t p : ℕ}

/-! ### Pareto fronts -/

/-- The (cost, makespan) pairs of the feasible plans. -/
def achievable (N : Network n) (c : Fin n → ℕ) (t p : ℕ) : Set (ℕ × ℕ) :=
  {x | ∃ P : Plan n t p, Feasible N P ∧ (planCost c P, planMakespan P) = x}

/-- `F` is the Pareto front of `S` (for the product order on (cost, makespan)): its points are in
`S`, weakly dominate every point of `S`, and are pairwise incomparable. -/
structure IsParetoFront {α : Type*} [PartialOrder α] (S : Set α) (F : List α) : Prop where
  achieved : ∀ x ∈ F, x ∈ S
  dominates : ∀ y ∈ S, ∃ x ∈ F, x ≤ y
  antichain : F.Pairwise fun a b => ¬ a ≤ b ∧ ¬ b ≤ a

/-- A Pareto front lists exactly the minimal elements. -/
theorem IsParetoFront.mem_iff_minimal {α : Type*} [PartialOrder α] {S : Set α} {F : List α}
    (h : IsParetoFront S F) (x : α) : x ∈ F ↔ Minimal (· ∈ S) x := by
  constructor
  · intro hx
    refine ⟨h.achieved x hx, fun y hy hyx => ?_⟩
    obtain ⟨x', hx', hx'y⟩ := h.dominates y hy
    have hx'x : x' ≤ x := hx'y.trans hyx
    by_cases heq : x' = x
    · subst heq
      exact hx'y
    · exfalso
      have : Std.Symm fun a b : α => ¬ a ≤ b ∧ ¬ b ≤ a := ⟨fun _ _ h => ⟨h.2, h.1⟩⟩
      exact (h.antichain.forall hx' hx heq).1 hx'x
  · intro ⟨hx, hmin⟩
    obtain ⟨x', hx', hx'x⟩ := h.dominates x hx
    have := le_antisymm hx'x (hmin (h.achieved x' hx') hx'x)
    exact this ▸ hx'

/-! ### Closed-form bounds -/

/-- The least value of a function on `Fin n` (`0` if `n = 0`). -/
def minOf (f : Fin n → ℕ) : ℕ :=
  if h : 0 < n then univ.inf' ⟨⟨0, h⟩, mem_univ _⟩ f else 0

theorem minOf_le (f : Fin n → ℕ) (i : Fin n) : minOf f ≤ f i := by
  have h : 0 < n := Fin.pos i
  simp only [minOf, h, dite_true]
  exact Finset.inf'_le _ (mem_univ i)

theorem card_mul_minOf_le_sum (f : Fin n → ℕ) (Y : Multiset (Fin n)) :
    Y.card * minOf f ≤ (Y.map f).sum := by
  have := Multiset.card_nsmul_le_sum (s := Y.map f) (a := minOf f) fun x hx => by
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.mp hx
    exact minOf_le f i
  simpa using this

/-- Some group has at least `⌈size / p⌉` landings. -/
theorem exists_ceil_le_card (Y : Groups n p) (hp : 1 ≤ p) :
    ∃ k, (size Y + p - 1) / p ≤ (Y k).card := by
  by_contra hall
  push Not at hall
  set q := (size Y + p - 1) / p
  have h₁ : ∑ k, ((Y k).card + 1) ≤ ∑ _k : Fin p, q := Finset.sum_le_sum fun k _ => hall k
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one] at h₁
  have h₂ : q * p ≤ size Y + p - 1 := Nat.div_mul_le_self _ _
  rw [mul_comm] at h₂
  change size Y + p ≤ p * q at h₁
  omega

end ZenoFront
