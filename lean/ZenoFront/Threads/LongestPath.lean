/-
Copyright (c) 2026 Hother. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Order.Monoid.WithTop
public import Mathlib.Algebra.Order.Group.Int
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.List.Nodup
public import Mathlib.Data.List.Perm.Subperm
public import Mathlib.Order.Bounds.Defs

/-!
# Difference constraints and longest walks

A system of *difference constraints* on integers indexed by a type `ι` is a list of *arcs*
`(u, v, w)`, each standing for the constraint `x u + w ≤ x v`. This file proves the classical
facts about such a system, with the Bellman–Ford iteration as the tool, and makes the answer
computable. Mathlib has no longest or shortest paths in weighted graphs; the file is
self-contained and uses nothing of the rest of the library.

## Main definitions

* `ZenoFront.LongestPath.Feasible`: `x` satisfies every constraint.
* `ZenoFront.LongestPath.IsWalk`, `ZenoFront.LongestPath.weight`: walks along the arcs and their
  weight.
* `ZenoFront.LongestPath.NoPosCycle`: no closed walk has a positive weight.
* `ZenoFront.LongestPath.dist`: `dist A s k v` is the largest weight of a walk from `s` to `v`
  with at most `k` arcs, `⊥` if there is none (Bellman–Ford).
* `ZenoFront.LongestPath.Closed`: a table of values that no arc improves.

## Main results

* `ZenoFront.LongestPath.Feasible.noPosCycle`: a feasible system has no closed walk of positive
  weight.
* `ZenoFront.LongestPath.closed_dist_of_noPosCycle`: without such a walk, the table after as many
  rounds as there are arcs is closed.
* `ZenoFront.LongestPath.Closed.feasible`: a closed table that is finite at the origin of every
  arc is a solution.
* `ZenoFront.LongestPath.feasible_iff_noPosCycle`, `ZenoFront.LongestPath.feasible_iff_closed`:
  when the origin of every arc is reached from `s`, a solution exists iff no closed walk has a
  positive weight, iff the table is closed (which is decidable).
* `ZenoFront.LongestPath.Feasible.dist_le`: the table is the least solution above `x s`.
* `ZenoFront.LongestPath.dist_eq_coe_iff_isGreatest`: without closed walk of positive weight,
  the table gives the largest weight of a walk from `s`.
-/

@[expose] public section

namespace ZenoFront.LongestPath

variable {ι : Type*}

/-- An arc `(u, v, w)` from `u` to `v` of weight `w`: the constraint `x u + w ≤ x v`. -/
abbrev Arc (ι : Type*) := ι × ι × ℤ

/-- `x` satisfies the difference constraints of the arcs. -/
def Feasible (A : List (Arc ι)) (x : ι → ℤ) : Prop := ∀ a ∈ A, x a.1 + a.2.2 ≤ x a.2.1

/-- `IsWalk A u l v`: the arcs `l` are arcs of `A` and form a walk from `u` to `v`. -/
def IsWalk (A : List (Arc ι)) : ι → List (Arc ι) → ι → Prop
  | u, [], v => u = v
  | u, a :: l, v => a ∈ A ∧ a.1 = u ∧ IsWalk A a.2.1 l v

/-- The weight of a list of arcs. -/
def weight (l : List (Arc ι)) : ℤ := (l.map fun a => a.2.2).sum

/-- No closed walk has a positive weight. -/
def NoPosCycle (A : List (Arc ι)) : Prop := ∀ c l, IsWalk A c l c → weight l ≤ 0

/-! ### Walks -/

@[simp] theorem weight_nil : weight ([] : List (Arc ι)) = 0 := rfl

@[simp] theorem weight_cons (a : Arc ι) (l : List (Arc ι)) :
    weight (a :: l) = a.2.2 + weight l := by
  simp [weight]

@[simp] theorem weight_append (l₁ l₂ : List (Arc ι)) :
    weight (l₁ ++ l₂) = weight l₁ + weight l₂ := by
  simp [weight]

variable {A : List (Arc ι)}

theorem isWalk_append {l₁ l₂ : List (Arc ι)} {u v : ι} :
    IsWalk A u (l₁ ++ l₂) v ↔ ∃ c, IsWalk A u l₁ c ∧ IsWalk A c l₂ v := by
  induction l₁ generalizing u with
  | nil =>
    constructor
    · exact fun h => ⟨u, rfl, h⟩
    · rintro ⟨c, rfl, h⟩
      exact h
  | cons a l ih =>
    constructor
    · rintro ⟨ha, hu, h⟩
      obtain ⟨c, h₁, h₂⟩ := ih.mp h
      exact ⟨c, ⟨ha, hu, h₁⟩, h₂⟩
    · rintro ⟨c, ⟨ha, hu, h₁⟩, h₂⟩
      exact ⟨ha, hu, ih.mpr ⟨c, h₁, h₂⟩⟩

theorem isWalk_singleton {a : Arc ι} {u v : ι} :
    IsWalk A u [a] v ↔ a ∈ A ∧ a.1 = u ∧ a.2.1 = v := Iff.rfl

/-- A walk extended by an arc that leaves its end. -/
theorem IsWalk.concat {l : List (Arc ι)} {u : ι} {a : Arc ι} (h : IsWalk A u l a.1)
    (ha : a ∈ A) : IsWalk A u (l ++ [a]) a.2.1 :=
  isWalk_append.mpr ⟨a.1, h, ha, rfl, rfl⟩

/-- A walk ends at one vertex. -/
theorem IsWalk.end_unique {l : List (Arc ι)} {u v v' : ι} (h : IsWalk A u l v)
    (h' : IsWalk A u l v') : v = v' := by
  induction l generalizing u with
  | nil => exact h.symm.trans h'
  | cons a l ih => exact ih h.2.2 h'.2.2

/-- Along a walk the values of a solution rise by at least its weight. -/
theorem Feasible.weight_le {x : ι → ℤ} (hx : Feasible A x) {l : List (Arc ι)} {u v : ι}
    (h : IsWalk A u l v) : x u + weight l ≤ x v := by
  induction l generalizing u with
  | nil =>
    obtain rfl : u = v := h
    simp
  | cons a l ih =>
    obtain ⟨ha, rfl, h⟩ := h
    have := hx a ha
    have := ih h
    rw [weight_cons]
    omega

/-- **A feasible system has no closed walk of positive weight.** -/
theorem Feasible.noPosCycle {x : ι → ℤ} (hx : Feasible A x) : NoPosCycle A := fun c l h => by
  have := hx.weight_le h
  omega

/-- A list whose images under `f` repeat splits around two elements with the same image. -/
theorem exists_split_of_not_nodup_map {α β : Type*} (f : α → β) :
    ∀ l : List α, ¬(l.map f).Nodup →
      ∃ l₁ a l₂ b l₃, l = (l₁ ++ [a]) ++ (l₂ ++ [b]) ++ l₃ ∧ f a = f b
  | [], h => absurd List.nodup_nil h
  | x :: l, h => by
    rw [List.map_cons, List.nodup_cons, not_and_or, not_not] at h
    rcases h with h | h
    · obtain ⟨b, hb, hfb⟩ := List.mem_map.mp h
      obtain ⟨l₂, l₃, rfl⟩ := List.append_of_mem hb
      exact ⟨[], x, l₂, b, l₃, by simp, hfb.symm⟩
    · obtain ⟨l₁, a, l₂, b, l₃, rfl, hab⟩ := exists_split_of_not_nodup_map f l h
      exact ⟨x :: l₁, a, l₂, b, l₃, by simp, hab⟩

theorem IsWalk.mem {l : List (Arc ι)} {u v : ι} (h : IsWalk A u l v) : ∀ a ∈ l, a ∈ A := by
  induction l generalizing u with
  | nil => simp
  | cons a l ih =>
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact h.1
    · exact ih h.2.2 b hb

/-- The end of a walk that ends with the arc `a` is the head of `a`. -/
theorem IsWalk.end_concat {l : List (Arc ι)} {u v : ι} {a : Arc ι}
    (h : IsWalk A u (l ++ [a]) v) : v = a.2.1 := by
  obtain ⟨c, -, -, -, h⟩ := isWalk_append.mp h
  exact h.symm

/-- **Without closed walk of positive weight, a walk may be taken with at most as many arcs as
the system has**: a longer walk passes twice through a vertex, and the closed part is removed. -/
theorem NoPosCycle.exists_short (hA : NoPosCycle A) :
    ∀ (m : ℕ) (l : List (Arc ι)) (u v : ι), l.length ≤ m → IsWalk A u l v →
      ∃ l', IsWalk A u l' v ∧ l'.length ≤ A.length ∧ weight l ≤ weight l'
  | 0, l, u, v, hm, h => ⟨l, h, by omega, le_rfl⟩
  | m + 1, l, u, v, hm, h => by
    by_cases hlen : l.length ≤ A.length
    · exact ⟨l, h, hlen, le_rfl⟩
    have hnd : ¬(l.map fun a => a.2.1).Nodup := fun hnd => by
      have hsub : (l.map fun a => a.2.1) ⊆ A.map fun a => a.2.1 := fun x hx => by
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
        exact List.mem_map.mpr ⟨a, h.mem a ha, rfl⟩
      have := (hnd.subperm hsub).length_le
      simp only [List.length_map] at this
      exact hlen this
    obtain ⟨l₁, a, l₂, b, l₃, rfl, hab⟩ := exists_split_of_not_nodup_map _ l hnd
    obtain ⟨c, h₁₂, h₃⟩ := isWalk_append.mp h
    obtain ⟨c', h₁, h₂⟩ := isWalk_append.mp h₁₂
    obtain rfl := h₁.end_concat
    obtain rfl := h₂.end_concat
    rw [← hab] at h₃
    have hcyc := hA _ _ (hab ▸ h₂)
    obtain ⟨l', hl', hlen', hw⟩ := hA.exists_short m ((l₁ ++ [a]) ++ l₃) u v
      (by simp only [List.length_append, List.length_cons, List.length_nil] at hm ⊢; omega)
      (isWalk_append.mpr ⟨_, h₁, h₃⟩)
    refine ⟨l', hl', hlen', ?_⟩
    simp only [weight_append] at hw hcyc ⊢
    omega

/-! ### The Bellman–Ford iteration -/

section Dist

variable [DecidableEq ι]

/-- A value of a table is `⊥` or an integer. -/
theorem eq_bot_or_coe (x : WithBot ℤ) : x = ⊥ ∨ ∃ z : ℤ, x = z := by
  induction x with
  | bot => exact Or.inl rfl
  | coe z => exact Or.inr ⟨z, rfl⟩

/-- One round: the value at `v` is raised to the best value that an arc into `v` gives. -/
def relax (A : List (Arc ι)) (d : ι → WithBot ℤ) (v : ι) : WithBot ℤ :=
  A.foldr (fun a acc => if a.2.1 = v then acc ⊔ (d a.1 + (a.2.2 : WithBot ℤ)) else acc) (d v)

/-- `dist A s k v`: the largest weight of a walk from `s` to `v` with at most `k` arcs, `⊥` if
there is none. -/
def dist (A : List (Arc ι)) (s : ι) : ℕ → ι → WithBot ℤ
  | 0 => fun v => if v = s then 0 else ⊥
  | k + 1 => relax A (dist A s k)

/-- A table that no arc improves. -/
def Closed (A : List (Arc ι)) (d : ι → WithBot ℤ) : Prop :=
  ∀ a ∈ A, d a.1 + (a.2.2 : WithBot ℤ) ≤ d a.2.1

instance (A : List (Arc ι)) (d : ι → WithBot ℤ) : Decidable (Closed A d) :=
  inferInstanceAs (Decidable (∀ a ∈ A, d a.1 + (a.2.2 : WithBot ℤ) ≤ d a.2.1))

theorem le_relax (A : List (Arc ι)) (d : ι → WithBot ℤ) (v : ι) : d v ≤ relax A d v := by
  unfold relax
  induction A with
  | nil => exact le_rfl
  | cons a A ih =>
    rw [List.foldr_cons]
    split_ifs
    · exact ih.trans le_sup_left
    · exact ih

theorem add_le_relax {d : ι → WithBot ℤ} {a : Arc ι} (ha : a ∈ A) :
    d a.1 + (a.2.2 : WithBot ℤ) ≤ relax A d a.2.1 := by
  unfold relax
  induction A with
  | nil => simp at ha
  | cons b A ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp ha with rfl | ha
    · simp only [↓reduceIte]
      exact le_sup_right
    · split_ifs
      · exact (ih ha).trans le_sup_left
      · exact ih ha

/-- The value after a round is the old one or the one that an arc gives. -/
theorem relax_eq (A : List (Arc ι)) (d : ι → WithBot ℤ) (v : ι) :
    relax A d v = d v ∨ ∃ a ∈ A, a.2.1 = v ∧ relax A d v = d a.1 + (a.2.2 : WithBot ℤ) := by
  unfold relax
  induction A with
  | nil => exact Or.inl rfl
  | cons b A ih =>
    rw [List.foldr_cons]
    split_ifs with hb
    · rcases le_total (d b.1 + (b.2.2 : WithBot ℤ))
        (A.foldr (fun a acc => if a.2.1 = v then acc ⊔ (d a.1 + (a.2.2 : WithBot ℤ)) else acc)
          (d v)) with h | h
      · rw [sup_eq_left.mpr h]
        rcases ih with ih | ⟨a, ha, hav, ih⟩
        · exact Or.inl ih
        · exact Or.inr ⟨a, List.mem_cons_of_mem _ ha, hav, ih⟩
      · rw [sup_eq_right.mpr h]
        exact Or.inr ⟨b, List.mem_cons_self, hb, rfl⟩
    · rcases ih with ih | ⟨a, ha, hav, ih⟩
      · exact Or.inl ih
      · exact Or.inr ⟨a, List.mem_cons_of_mem _ ha, hav, ih⟩

/-- A closed table is a fixed point of a round. -/
theorem Closed.relax_eq {d : ι → WithBot ℤ} (h : Closed A d) : relax A d = d := by
  funext v
  rcases LongestPath.relax_eq A d v with h' | ⟨a, ha, rfl, h'⟩
  · exact h'
  · exact le_antisymm (h'.trans_le (h a ha)) (le_relax A d _)

@[simp] theorem dist_zero (s v : ι) : dist A s 0 v = if v = s then 0 else ⊥ := rfl

@[simp] theorem dist_succ (s : ι) (k : ℕ) : dist A s (k + 1) = relax A (dist A s k) := rfl

theorem dist_le_succ (s : ι) (k : ℕ) (v : ι) : dist A s k v ≤ dist A s (k + 1) v :=
  le_relax A _ v

theorem dist_mono (s : ι) {k k' : ℕ} (h : k ≤ k') (v : ι) : dist A s k v ≤ dist A s k' v := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (dist_le_succ s _ v)

/-- The origin is reached. -/
theorem zero_le_dist_self (s : ι) (k : ℕ) : (0 : WithBot ℤ) ≤ dist A s k s := by
  have := dist_mono (A := A) s (Nat.zero_le k) s
  simpa using this

/-- If no arc enters the origin, its value stays `0`. -/
theorem dist_self_eq_zero {s : ι} (hs : ∀ a ∈ A, a.2.1 ≠ s) (k : ℕ) : dist A s k s = 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rcases relax_eq A (dist A s k) s with h | ⟨a, ha, has, -⟩
    · rw [dist_succ, h, ih]
    · exact absurd has (hs a ha)

/-- **A finite value of the table is the weight of a walk** from the origin with at most `k`
arcs. -/
theorem exists_isWalk_of_dist_eq {s : ι} : ∀ (k : ℕ) (v : ι) (z : ℤ), dist A s k v = z →
    ∃ l, IsWalk A s l v ∧ l.length ≤ k ∧ weight l = z
  | 0, v, z, h => by
    rw [dist_zero] at h
    split_ifs at h with hv
    · have : z = 0 := by exact_mod_cast h.symm
      exact ⟨[], hv.symm, le_rfl, by simp [this]⟩
    · exact absurd h WithBot.bot_ne_coe
  | k + 1, v, z, h => by
    rcases relax_eq A (dist A s k) v with h' | ⟨a, ha, rfl, h'⟩
    · obtain ⟨l, hl, hlen, hw⟩ := exists_isWalk_of_dist_eq k v z (by rwa [dist_succ, h'] at h)
      exact ⟨l, hl, by omega, hw⟩
    · rw [dist_succ] at h
      rw [h] at h'
      obtain ⟨z', hz'⟩ : ∃ z' : ℤ, dist A s k a.1 = z' := by
        rcases eq_bot_or_coe (dist A s k a.1) with hd | hd
        · rw [hd] at h'
          exact absurd h' (by simp)
        · exact hd
      rw [hz'] at h'
      have hz : z = z' + a.2.2 := by exact_mod_cast h'
      obtain ⟨l, hl, hlen, hw⟩ := exists_isWalk_of_dist_eq k a.1 z' hz'
      exact ⟨l ++ [a], hl.concat ha,
        by simp only [List.length_append, List.length_cons, List.length_nil]; omega,
        by simp [hw, hz]⟩

/-- **The table bounds the weight of every walk** from the origin with at most `k` arcs. -/
theorem IsWalk.weight_le_dist {s : ι} : ∀ (k : ℕ) (l : List (Arc ι)) (v : ι), IsWalk A s l v →
    l.length ≤ k → (weight l : WithBot ℤ) ≤ dist A s k v
  | 0, l, v, h, hlen => by
    obtain rfl : l = [] := List.length_eq_zero_iff.mp (by omega)
    obtain rfl : s = v := h
    simp
  | k + 1, l, v, h, hlen => by
    rcases List.eq_nil_or_concat l with rfl | ⟨l', a, rfl⟩
    · obtain rfl : s = v := h
      simpa using zero_le_dist_self (A := A) s (k + 1)
    · rw [List.concat_eq_append] at h hlen ⊢
      obtain ⟨c, h₁, ha, rfl, rfl⟩ := isWalk_append.mp h
      have ih := IsWalk.weight_le_dist k l' a.1 h₁
        (by simp only [List.length_append, List.length_cons, List.length_nil] at hlen; omega)
      calc (weight (l' ++ [a]) : WithBot ℤ)
          = (weight l' : WithBot ℤ) + (a.2.2 : WithBot ℤ) := by
            simp [weight_append, WithBot.coe_add]
        _ ≤ dist A s k a.1 + (a.2.2 : WithBot ℤ) := by gcongr
        _ ≤ dist A s (k + 1) a.2.1 := add_le_relax ha

/-- **The table is below every solution**, counted from the origin. -/
theorem Feasible.dist_le {x : ι → ℤ} (hx : Feasible A x) {s v : ι} {k : ℕ} {z : ℤ}
    (h : dist A s k v = z) : x s + z ≤ x v := by
  obtain ⟨l, hl, -, rfl⟩ := exists_isWalk_of_dist_eq k v z h
  exact hx.weight_le hl

/-- **Without closed walk of positive weight the table after `|A|` rounds is closed.** -/
theorem closed_dist_of_noPosCycle (hA : NoPosCycle A) (s : ι) :
    Closed A (dist A s A.length) := by
  intro a ha
  rcases eq_bot_or_coe (dist A s A.length a.1) with hd | ⟨z, hd⟩
  · simp [hd]
  rw [hd]
  obtain ⟨l, hl, -, hw⟩ := exists_isWalk_of_dist_eq _ _ z hd
  obtain ⟨l', hl', hlen', hw'⟩ := hA.exists_short _ _ _ _ le_rfl (hl.concat ha)
  refine le_trans ?_ (hl'.weight_le_dist _ _ _ hlen')
  have : z + a.2.2 ≤ weight l' := by
    simp only [weight_append, weight_cons, weight_nil, hw] at hw'
    omega
  exact_mod_cast this

omit [DecidableEq ι] in
/-- **A closed table that is finite at the origin of every arc is a solution.** -/
theorem Closed.feasible {d : ι → WithBot ℤ} (h : Closed A d) (hd : ∀ a ∈ A, d a.1 ≠ ⊥) :
    Feasible A fun v => (d v).unbotD 0 := by
  intro a ha
  obtain ⟨z, hz⟩ := WithBot.ne_bot_iff_exists.mp (hd a ha)
  have h' := h a ha
  rw [← hz] at h'
  rcases eq_bot_or_coe (d a.2.1) with hv | ⟨z', hv⟩
  · rw [hv] at h'
    exact absurd (le_bot_iff.mp h') (by simp [← WithBot.coe_add])
  · rw [hv] at h'
    have : z + a.2.2 ≤ z' := by exact_mod_cast h'
    simpa [← hz, hv] using this

/-- **A system whose arcs leave vertices reached from `s` has a solution iff the table after
`|A|` rounds is closed.** The right-hand side is decidable. -/
theorem feasible_iff_closed {s : ι}
    (hreach : Closed A (dist A s A.length) → ∀ a ∈ A, dist A s A.length a.1 ≠ ⊥) :
    (∃ x, Feasible A x) ↔ Closed A (dist A s A.length) :=
  ⟨fun ⟨_, hx⟩ => closed_dist_of_noPosCycle hx.noPosCycle s,
    fun h => ⟨_, h.feasible (hreach h)⟩⟩

/-- **A system whose arcs leave vertices reached from `s` has a solution iff no closed walk has
a positive weight.** -/
theorem feasible_iff_noPosCycle {s : ι}
    (hreach : Closed A (dist A s A.length) → ∀ a ∈ A, dist A s A.length a.1 ≠ ⊥) :
    (∃ x, Feasible A x) ↔ NoPosCycle A :=
  ⟨fun ⟨_, hx⟩ => hx.noPosCycle,
    fun h => (feasible_iff_closed hreach).mpr (closed_dist_of_noPosCycle h s)⟩

/-- **The table is the largest weight of a walk**: without closed walk of positive weight, the
value at `v` after `|A|` rounds is `z` iff `z` is the largest weight of a walk from `s` to
`v`. -/
theorem dist_eq_coe_iff_isGreatest (hA : NoPosCycle A) {s v : ι} {z : ℤ} :
    dist A s A.length v = z ↔ IsGreatest {w | ∃ l, IsWalk A s l v ∧ weight l = w} z := by
  have hub : ∀ l, IsWalk A s l v → (weight l : WithBot ℤ) ≤ dist A s A.length v := fun l hl => by
    obtain ⟨l', hl', hlen', hw'⟩ := hA.exists_short _ _ _ _ le_rfl hl
    exact le_trans (by exact_mod_cast hw') (hl'.weight_le_dist _ _ _ hlen')
  constructor
  · intro h
    obtain ⟨l, hl, -, hw⟩ := exists_isWalk_of_dist_eq _ _ z h
    refine ⟨⟨l, hl, hw⟩, ?_⟩
    rintro _ ⟨l', hl', rfl⟩
    have := hub l' hl'
    rw [h] at this
    exact_mod_cast this
  · rintro ⟨⟨l, hl, rfl⟩, hmax⟩
    have hle := hub l hl
    rcases eq_bot_or_coe (dist A s A.length v) with hd | ⟨z', hd⟩
    · rw [hd] at hle
      exact absurd (le_bot_iff.mp hle) (by simp)
    · rw [hd] at hle
      obtain ⟨l', hl', -, hw'⟩ := exists_isWalk_of_dist_eq _ _ z' hd
      have h₁ : weight l ≤ z' := by exact_mod_cast hle
      have h₂ : z' ≤ weight l := hmax ⟨l', hl', hw'⟩
      rw [hd, le_antisymm h₁ h₂]

end Dist

end ZenoFront.LongestPath
