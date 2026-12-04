/-
Copyright (c) 2026 Hother. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Multiset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.PEquiv
public import Mathlib.Logic.Relation
public import Mathlib.Data.List.Chain
public import Mathlib.Data.Fintype.Card
public import Mathlib.GroupTheory.Perm.List

/-!
# Partial injections of a finite type: tracks and loops

The successions of the aligned proof (`doc/theory/aligned-conjecture.md`) are partial injections
of a finite set: the next leg of a plane, the next leg of a passenger, the next segment along the
arrows, the next pair of a plane. They are `PEquiv`s here, so that exchanging two values is a
composition with a transposition, and the inverse map comes for free.

For a partial injection `f` of a finite type, an element without predecessor is a *source*. The
elements reached from a source form its *track* (`OnTrack`), a list without repetition that ends
at an element without successor (`walk`). The other elements lie on cycles, and `f` permutes them
(`exists_succ_of_not_onTrack`, `sum_not_onTrack`).

## Main results

* `pequivOfRel`: the partial injection of a functional and injective relation.
* `Reach`: reachability, with `Reach.total_right` and `Reach.total_left` (two elements reached
  from one element, or reaching one element, are comparable).
* `OnTrack.not_reach_of_step`: a track has no cycle.
* `walk`, `mem_walk`, `walk_isChain`, `walk_nodup`, `walk_getLast?`: the track of an element as a
  list.
* `sum_not_onTrack`: a sum over the cycles does not change when `f` is applied.
* `prod_formPerm_apply_of_mem`, `prod_formPerm_apply_of_notMem`: a product of cycles on disjoint
  lists.
-/

@[expose] public section

namespace ZenoFront

open Finset

variable {α β : Type*}

/-! ### The partial injection of a relation -/

open Classical in
/-- The partial injection of a relation that is functional and injective. -/
noncomputable def pequivOfRel (r : α → β → Prop) (h₁ : ∀ a b b', r a b → r a b' → b = b')
    (h₂ : ∀ a a' b, r a b → r a' b → a = a') : α ≃. β where
  toFun a := if h : ∃ b, r a b then some h.choose else none
  invFun b := if h : ∃ a, r a b then some h.choose else none
  inv a b := by
    constructor
    · intro h
      by_cases hb : ∃ a, r a b
      · simp only [hb, ↓reduceDIte] at h
        have hab : r a b := Option.some.inj h ▸ hb.choose_spec
        have ha : ∃ b, r a b := ⟨b, hab⟩
        simp only [ha, ↓reduceDIte]
        exact congrArg some (h₁ a _ _ ha.choose_spec hab)
      · simp only [hb, ↓reduceDIte] at h
        cases h
    · intro h
      by_cases ha : ∃ b, r a b
      · simp only [ha, ↓reduceDIte] at h
        have hab : r a b := Option.some.inj h ▸ ha.choose_spec
        have hb : ∃ a, r a b := ⟨a, hab⟩
        simp only [hb, ↓reduceDIte]
        exact congrArg some (h₂ _ a b hb.choose_spec hab)
      · simp only [ha, ↓reduceDIte] at h
        cases h

theorem pequivOfRel_eq_some {r : α → β → Prop} {h₁ : ∀ a b b', r a b → r a b' → b = b'}
    {h₂ : ∀ a a' b, r a b → r a' b → a = a'} {a : α} {b : β} :
    pequivOfRel r h₁ h₂ a = some b ↔ r a b := by
  classical
  change (if h : ∃ b, r a b then some h.choose else none) = some b ↔ r a b
  constructor
  · intro h
    by_cases ha : ∃ b, r a b
    · simp only [ha, ↓reduceDIte] at h
      exact Option.some.inj h ▸ ha.choose_spec
    · simp only [ha, ↓reduceDIte] at h
      cases h
  · intro h
    have ha : ∃ b, r a b := ⟨b, h⟩
    simp only [ha, ↓reduceDIte]
    exact congrArg some (h₁ a _ _ ha.choose_spec h)

theorem pequivOfRel_symm_eq_some {r : α → β → Prop} {h₁ : ∀ a b b', r a b → r a b' → b = b'}
    {h₂ : ∀ a a' b, r a b → r a' b → a = a'} {a : α} {b : β} :
    (pequivOfRel r h₁ h₂).symm b = some a ↔ r a b := by
  rw [PEquiv.eq_some_iff, pequivOfRel_eq_some]

theorem pequivOfRel_eq_none {r : α → β → Prop} {h₁ : ∀ a b b', r a b → r a b' → b = b'}
    {h₂ : ∀ a a' b, r a b → r a' b → a = a'} {a : α} :
    pequivOfRel r h₁ h₂ a = none ↔ ∀ b, ¬ r a b := by
  rw [Option.eq_none_iff_forall_ne_some]
  exact forall_congr' fun b => not_congr pequivOfRel_eq_some

theorem pequivOfRel_symm_eq_none {r : α → β → Prop} {h₁ : ∀ a b b', r a b → r a b' → b = b'}
    {h₂ : ∀ a a' b, r a b → r a' b → a = a'} {b : β} :
    (pequivOfRel r h₁ h₂).symm b = none ↔ ∀ a, ¬ r a b := by
  rw [Option.eq_none_iff_forall_ne_some]
  exact forall_congr' fun a => not_congr pequivOfRel_symm_eq_some

/-- Composing with a transposition exchanges two values. -/
theorem swap_trans_apply [DecidableEq α] (f : α ≃. β) (a b x : α) :
    (Equiv.swap a b).toPEquiv.trans f x = f (Equiv.swap a b x) := rfl

theorem swap_trans_symm_eq_some [DecidableEq α] (f : α ≃. β) (a b x : α) (y : β) :
    ((Equiv.swap a b).toPEquiv.trans f).symm y = some x ↔ f.symm y = some (Equiv.swap a b x) := by
  rw [PEquiv.eq_some_iff, swap_trans_apply, PEquiv.eq_some_iff]

theorem swap_trans_symm_eq_none [DecidableEq α] (f : α ≃. β) (a b : α) (y : β) :
    ((Equiv.swap a b).toPEquiv.trans f).symm y = none ↔ f.symm y = none := by
  rw [Option.eq_none_iff_forall_ne_some, Option.eq_none_iff_forall_ne_some]
  constructor
  · intro h x hx
    exact h (Equiv.swap a b x) ((swap_trans_symm_eq_some f a b _ y).mpr (by simpa using hx))
  · intro h x hx
    exact h _ ((swap_trans_symm_eq_some f a b x y).mp hx)

/-! ### Reachability -/

variable {f : α ≃. α} {a b c : α}

/-- `b` is reached from `a` by following `f`. -/
abbrev Reach (f : α ≃. α) : α → α → Prop := Relation.ReflTransGen fun a b => f a = some b

/-- The reflexive transitive closure is monotone. -/
theorem reflTransGen_mono {r p : α → α → Prop} (h : ∀ a b, r a b → p a b) {a b : α}
    (hab : Relation.ReflTransGen r a b) : Relation.ReflTransGen p a b := by
  induction hab with
  | refl => exact .refl
  | tail _ h' ih => exact ih.tail (h _ _ h')

theorem reach_symm : Reach f.symm a b ↔ Reach f b a := by
  constructor
  · intro h
    exact Relation.reflTransGen_swap.mp (reflTransGen_mono (fun x y hxy => f.eq_some_iff.mp hxy) h)
  · intro h
    exact reflTransGen_mono (fun x y hxy => f.eq_some_iff.mpr hxy)
      (Relation.reflTransGen_swap.mpr h)

/-- Two elements reached from one element are comparable. -/
theorem Reach.total_right (h₁ : Reach f a b) (h₂ : Reach f a c) : Reach f b c ∨ Reach f c b := by
  induction h₁ with
  | refl => exact Or.inl h₂
  | tail _ hbc ih =>
    rcases ih with h | h
    · rcases h.cases_head with rfl | ⟨d, hd, hdc⟩
      · exact Or.inr (Relation.ReflTransGen.single hbc)
      · obtain rfl : d = _ := Option.some.inj (hd.symm.trans hbc)
        exact Or.inl hdc
    · exact Or.inr (h.tail hbc)

/-- Two elements that reach one element are comparable. -/
theorem Reach.total_left (h₁ : Reach f a c) (h₂ : Reach f b c) : Reach f a b ∨ Reach f b a := by
  rcases (reach_symm.mpr h₁).total_right (reach_symm.mpr h₂) with h | h
  · exact Or.inr (reach_symm.mp h)
  · exact Or.inl (reach_symm.mp h)

theorem Reach.eq_of_sink (h : Reach f a b) (ha : f a = none) : a = b := by
  rcases h.cases_head with rfl | ⟨c, hc, -⟩
  · rfl
  · rw [ha] at hc
    cases hc

theorem Reach.eq_of_source (h : Reach f a b) (hb : f.symm b = none) : a = b := by
  rcases h.cases_tail with rfl | ⟨c, -, hc⟩
  · rfl
  · rw [← f.eq_some_iff, hb] at hc
    cases hc

/-- An element reached from `a`, other than `a`, has a predecessor reached from `a`. -/
theorem Reach.exists_pred (h : Reach f a b) (hne : a ≠ b) : ∃ c, Reach f a c ∧ f c = some b := by
  rcases h.cases_tail with rfl | h
  · exact absurd rfl hne
  · exact h

/-- An element that reaches `b`, other than `b`, has a successor that reaches `b`. -/
theorem Reach.exists_succ (h : Reach f a b) (hne : a ≠ b) : ∃ c, f a = some c ∧ Reach f c b := by
  rcases h.cases_head with rfl | h
  · exact absurd rfl hne
  · exact h

/-! ### Tracks -/

/-- `a` lies on the track of a source: it is reached from an element without predecessor. -/
def OnTrack (f : α ≃. α) (a : α) : Prop := ∃ s, f.symm s = none ∧ Reach f s a

theorem onTrack_of_source (h : f.symm a = none) : OnTrack f a := ⟨a, h, .refl⟩

theorem OnTrack.reach (h : OnTrack f a) (hab : Reach f a b) : OnTrack f b := by
  obtain ⟨s, hs, hsa⟩ := h
  exact ⟨s, hs, hsa.trans hab⟩

theorem OnTrack.step (h : OnTrack f a) (hab : f a = some b) : OnTrack f b :=
  h.reach (Relation.ReflTransGen.single hab)

theorem OnTrack.of_step (h : OnTrack f b) (hab : f a = some b) : OnTrack f a := by
  obtain ⟨s, hs, hsb⟩ := h
  rcases hsb.cases_tail with rfl | ⟨c, hsc, hcb⟩
  · rw [← f.eq_some_iff, hs] at hab
    cases hab
  · obtain rfl : c = a := f.inj hcb hab
    exact ⟨s, hs, hsc⟩

/-- **A track has no cycle.** -/
theorem OnTrack.not_reach_of_step (h : OnTrack f a) (hab : f a = some b) : ¬ Reach f b a := by
  obtain ⟨s, hs, hsa⟩ := h
  induction hsa generalizing b with
  | refl =>
    intro hba
    obtain rfl := hba.eq_of_source hs
    rw [← f.eq_some_iff, hs] at hab
    cases hab
  | tail _ hca ih =>
    intro hba
    rcases hba.cases_tail with rfl | ⟨e, hbe, hea⟩
    · obtain rfl := f.inj hca hab
      exact ih hab .refl
    · obtain rfl : e = _ := f.inj hea hca
      exact ih hca (Relation.ReflTransGen.head hab hbe)

/-- On a track, two elements that reach each other are equal. -/
theorem OnTrack.eq_of_reach (h : OnTrack f a) (hab : Reach f a b) (hba : Reach f b a) : a = b := by
  rcases hab.cases_head with rfl | ⟨c, hac, hcb⟩
  · rfl
  · exact absurd (hcb.trans hba) (h.not_reach_of_step hac)

/-- **The track of an element**, as a list: from the element on, without repetition, up to an
element without successor. -/
theorem OnTrack.exists_walk [Fintype α] (h : OnTrack f a) :
    ∃ l : List α, l.head? = some a ∧ l.IsChain (fun x y => f x = some y) ∧
      (∃ z, l.getLast? = some z ∧ f z = none) ∧ l.Nodup ∧ ∀ x, x ∈ l ↔ Reach f a x := by
  classical
  generalize hN : (univ.filter fun x => Reach f a x).card = N
  induction N using Nat.strong_induction_on generalizing a with
  | _ N ih =>
    cases hfa : f a with
    | none =>
      refine ⟨[a], rfl, List.isChain_singleton a, ⟨a, rfl, hfa⟩, List.nodup_singleton a,
        fun x => ?_⟩
      rw [List.mem_singleton]
      constructor
      · rintro rfl
        exact .refl
      · intro hx
        exact (hx.eq_of_sink hfa).symm
    | some b =>
      have hba : ¬ Reach f b a := h.not_reach_of_step hfa
      have hlt : (univ.filter fun x => Reach f b x).card < N := by
        rw [← hN]
        refine Finset.card_lt_card ⟨fun x hx => ?_, fun hsub => ?_⟩
        · rw [Finset.mem_filter] at hx ⊢
          exact ⟨hx.1, Relation.ReflTransGen.head hfa hx.2⟩
        · have := hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ a, .refl⟩)
          exact hba (Finset.mem_filter.mp this).2
      obtain ⟨l, hhead, hchain, ⟨z, hz, hfz⟩, hnd, hmem⟩ := ih _ hlt (h.step hfa) rfl
      obtain ⟨l', rfl⟩ := List.head?_eq_some_iff.mp hhead
      refine ⟨a :: b :: l', rfl, List.isChain_cons_cons.mpr ⟨hfa, hchain⟩,
        ⟨z, by rwa [List.getLast?_cons_cons], hfz⟩,
        List.nodup_cons.mpr ⟨fun hm => hba ((hmem a).mp hm), hnd⟩, fun x => ?_⟩
      rw [List.mem_cons, hmem]
      constructor
      · rintro (rfl | hx)
        · exact .refl
        · exact Relation.ReflTransGen.head hfa hx
      · intro hx
        rcases hx.cases_head with rfl | ⟨c, hc, hcx⟩
        · exact Or.inl rfl
        · obtain rfl : c = b := Option.some.inj (hc.symm.trans hfa)
          exact Or.inr hcx

open Classical in
/-- The track from `a`, as a list (`[a]` if `a` is on a cycle). -/
noncomputable def walk [Fintype α] (f : α ≃. α) (a : α) : List α :=
  if h : OnTrack f a then h.exists_walk.choose else [a]

section Walk

variable [Fintype α]

theorem walk_head? (h : OnTrack f a) : (walk f a).head? = some a := by
  simp only [walk, h, ↓reduceDIte]
  exact h.exists_walk.choose_spec.1

theorem walk_isChain (h : OnTrack f a) : (walk f a).IsChain fun x y => f x = some y := by
  simp only [walk, h, ↓reduceDIte]
  exact h.exists_walk.choose_spec.2.1

theorem walk_getLast? (h : OnTrack f a) : ∃ z, (walk f a).getLast? = some z ∧ f z = none := by
  simp only [walk, h, ↓reduceDIte]
  exact h.exists_walk.choose_spec.2.2.1

theorem walk_nodup (h : OnTrack f a) : (walk f a).Nodup := by
  simp only [walk, h, ↓reduceDIte]
  exact h.exists_walk.choose_spec.2.2.2.1

theorem mem_walk (h : OnTrack f a) {x : α} : x ∈ walk f a ↔ Reach f a x := by
  simp only [walk, h, ↓reduceDIte]
  exact h.exists_walk.choose_spec.2.2.2.2 x

theorem walk_ne_nil (h : OnTrack f a) : walk f a ≠ [] := by
  intro he
  have := walk_head? h
  rw [he] at this
  cases this

theorem walk_length_pos (h : OnTrack f a) : 0 < (walk f a).length :=
  List.length_pos_iff.mpr (walk_ne_nil h)

theorem walk_getElem_zero (h : OnTrack f a) : (walk f a)[0]'(walk_length_pos h) = a := by
  have := walk_head? h
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (walk_length_pos h)] at this
  exact Option.some.inj this

theorem walk_getElem_succ (h : OnTrack f a) {i : ℕ} (hi : i + 1 < (walk f a).length) :
    f (walk f a)[i] = some (walk f a)[i + 1] :=
  (walk_isChain h).getElem i hi

theorem walk_getElem_last (h : OnTrack f a) :
    f ((walk f a)[(walk f a).length - 1]'(by have := walk_length_pos h; omega)) = none := by
  obtain ⟨z, hz, hfz⟩ := walk_getLast? h
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem
    (by have := walk_length_pos h; omega)] at hz
  rw [Option.some.inj hz]
  exact hfz

theorem OnTrack.exists_sink (h : OnTrack f a) : ∃ z, Reach f a z ∧ f z = none := by
  obtain ⟨z, hz, hfz⟩ := walk_getLast? h
  exact ⟨z, (mem_walk h).mp (List.mem_of_getLast? hz), hfz⟩

/-- An element of a track that has a successor is not the last one. -/
theorem walk_lt_of_isSome (h : OnTrack f a) {i : ℕ} (hi : i < (walk f a).length)
    (hs : f (walk f a)[i] ≠ none) : i + 1 < (walk f a).length := by
  by_contra hlt
  have hlast := walk_getElem_last h
  have : (walk f a).length - 1 = i := by omega
  simp only [this] at hlast
  exact hs hlast

/-- The tracks of two sources do not meet. -/
theorem source_eq_of_mem_walk (ha : f.symm a = none) (hb : f.symm b = none) {x : α}
    (hxa : x ∈ walk f a) (hxb : x ∈ walk f b) : a = b := by
  have h₁ := (mem_walk (onTrack_of_source ha)).mp hxa
  have h₂ := (mem_walk (onTrack_of_source hb)).mp hxb
  rcases h₁.total_left h₂ with h | h
  · exact h.eq_of_source hb
  · exact (h.eq_of_source ha).symm

end Walk

/-! ### Cycles -/

theorem exists_pred_of_not_onTrack (h : ¬ OnTrack f a) : ∃ b, f b = some a ∧ ¬ OnTrack f b := by
  cases hfa : f.symm a with
  | none => exact absurd (onTrack_of_source hfa) h
  | some b => exact ⟨b, f.eq_some_iff.mp hfa, fun hb => h (hb.step (f.eq_some_iff.mp hfa))⟩

/-- An element on a cycle has a successor, which is on a cycle. -/
theorem exists_succ_of_not_onTrack [Finite α] (h : ¬ OnTrack f a) :
    ∃ b, f a = some b ∧ ¬ OnTrack f b := by
  classical
  let pred : {x // ¬ OnTrack f x} → {x // ¬ OnTrack f x} := fun x =>
    ⟨(exists_pred_of_not_onTrack x.2).choose, (exists_pred_of_not_onTrack x.2).choose_spec.2⟩
  have hpred : ∀ x, f (pred x).1 = some x.1 := fun x =>
    (exists_pred_of_not_onTrack x.2).choose_spec.1
  have hinj : Function.Injective pred := fun x y hxy => by
    have h₁ := hpred x
    rw [hxy, hpred y] at h₁
    exact Subtype.ext (Option.some.inj h₁).symm
  obtain ⟨x, hx⟩ := (Finite.injective_iff_surjective.mp hinj) ⟨a, h⟩
  have := hpred x
  rw [hx] at this
  exact ⟨x.1, this, x.2⟩

/-- **A sum over the cycles does not change when `f` is applied.** -/
theorem sum_not_onTrack [Fintype α] [DecidablePred fun a => ¬ OnTrack f a] (g : α → ℕ) :
    ∑ a ∈ univ.filter (fun a => ¬ OnTrack f a), (f a).elim 0 g =
      ∑ a ∈ univ.filter (fun a => ¬ OnTrack f a), g a := by
  refine Finset.sum_nbij (fun a => (f a).getD a) (fun a ha => ?_) (fun a ha a' ha' he => ?_)
    (fun b hb => ?_) (fun a ha => ?_)
  · obtain ⟨b, hb, hb'⟩ := exists_succ_of_not_onTrack (Finset.mem_filter.mp ha).2
    simp only [hb, Option.getD_some]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb'⟩
  · obtain ⟨b, hb, -⟩ := exists_succ_of_not_onTrack (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
    obtain ⟨b', hb', -⟩ :=
      exists_succ_of_not_onTrack (Finset.mem_filter.mp (Finset.mem_coe.mp ha')).2
    simp only [hb, hb', Option.getD_some] at he
    subst he
    exact f.inj hb hb'
  · obtain ⟨a, ha, ha'⟩ :=
      exists_pred_of_not_onTrack (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
    exact ⟨a, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha'⟩), by simp [ha]⟩
  · obtain ⟨b, hb, -⟩ := exists_succ_of_not_onTrack (Finset.mem_filter.mp ha).2
    simp [hb]

/-! ### Products of cycles on disjoint lists -/

section FormPerm

variable {κ : Type*} [DecidableEq α]

/-- A product of the cycles of lists that do not contain `x` fixes `x`. -/
theorem prod_formPerm_apply_of_notMem (g : κ → List α) : ∀ (l : List κ) (x : α),
    (∀ k ∈ l, x ∉ g k) → (l.map fun k => (g k).formPerm).prod x = x
  | [], _, _ => rfl
  | k :: l, x, h => by
    rw [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply,
      prod_formPerm_apply_of_notMem g l x fun k' hk' => h k' (List.mem_cons_of_mem _ hk'),
      List.formPerm_apply_of_notMem (h k List.mem_cons_self)]

/-- A product of the cycles of pairwise disjoint lists acts on each list as its cycle. -/
theorem prod_formPerm_apply_of_mem (g : κ → List α) : ∀ (l : List κ) (k : κ) (x : α),
    l.Pairwise (fun k k' => ∀ y, y ∈ g k → y ∉ g k') → k ∈ l → x ∈ g k →
    (l.map fun k => (g k).formPerm).prod x = (g k).formPerm x
  | [], _, _, _, hk, _ => absurd hk List.not_mem_nil
  | k₀ :: l, k, x, hpw, hk, hx => by
    rw [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply]
    obtain ⟨h₀, hl⟩ := List.pairwise_cons.mp hpw
    by_cases hkl : k ∈ l
    · rw [prod_formPerm_apply_of_mem g l k x hl hkl hx]
      refine List.formPerm_apply_of_notMem fun hm => ?_
      exact h₀ k hkl _ hm (List.formPerm_apply_mem_of_mem hx)
    · obtain rfl : k = k₀ := by
        rcases List.mem_cons.mp hk with h | h
        · exact h
        · exact absurd h hkl
      rw [prod_formPerm_apply_of_notMem g l x fun k' hk' hm => h₀ k' hk' x hx hm]

end FormPerm

end ZenoFront
