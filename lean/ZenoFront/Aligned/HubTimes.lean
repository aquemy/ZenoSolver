/-
Copyright (c) 2026 Hother. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ZenoFront.Aligned.LegSystem

/-!
# Hub times (Lemma 2.1 of the aligned proof), segments and chains

The aligned proof (`doc/theory/aligned-conjecture.md`, §2) keeps two facts of a plan with central
flights, both consequences of the hub triangles (T) (`Network.ATriHub2`).

**Lemma 2.1 (hub times)** (`hub_times`). Let legs follow one another through central cities
(`Hop`), the first leaving a hub `h` at time `σ` and the last arriving in a hub `h'` at time `φ`.
Then `σ + dur(h, x) + dur(x, h') ≤ φ` for every city `x` they land in: by (T), the arrival in
`x` is at least `σ + dur(h, x)` (`hop_fwd`) and the departure from `x` at most
`φ − dur(x, h')` (`hop_bwd`).

* (a) `LegSys.OK.seg_bound`: a *segment*, the legs of a plane from a hub departure `s` to the
  next hub arrival `e = seg s`, has `σ(s) + dur(h, x) + dur(x, h') ≤ φ(e)` for every city `x` it
  lands in.
* (b) `LegSys.OK.chain_bound`: the chain of a passenger, from its first leg to its last leg
  (`LegSys.last`), has `σ + d_x + d̄_x ≤ φ` for every city `x` it lands in.

Segments are not lists here: `LegSys.step` is the succession restricted to the legs that land in
a central city, a leg that leaves a hub is a source of `step`, and `seg` sends it to the end of
its track, a leg that arrives in a hub. `seg` is a bijection between the legs that leave a hub
(`LegSys.IsStart`) and the legs that arrive in a hub (`LegSys.IsEnd`).

## Main results

* `ZenoFront.hub_times`: **Lemma 2.1**.
* `ZenoFront.LegSys.step`, `ZenoFront.LegSys.seg`, `ZenoFront.LegSys.OK.exists_seg`,
  `ZenoFront.LegSys.OK.exists_seg_symm`: segments.
* `ZenoFront.LegSys.OK.seg_bound`: **Lemma 2.1(a)**.
* `ZenoFront.LegSys.last`, `ZenoFront.LegSys.OK.last_spec`: the last leg of a passenger.
* `ZenoFront.LegSys.OK.chain_bound`: **Lemma 2.1(b)**.
-/

@[expose] public section

namespace ZenoFront

open Finset

variable {n t p : ℕ} {ι : Type}

/-! ### Lemma 2.1 -/

section Bounds

variable {N : Network n} {leg : ι → Leg n t}

theorem Network.ATriHub2.hubDur_le_fwd (hT : N.ATriHub2) (h : Loc n) (y x : Fin n) :
    N.hubDur h x ≤ N.hubDur h y + N.dc y x := by
  unfold Network.hubDur
  split_ifs
  · exact (hT.1 y x).1
  · exact (hT.2 y x).1

theorem Network.ATriHub2.hubDur_le_bwd (hT : N.ATriHub2) (h : Loc n) (x y : Fin n) :
    N.hubDur h x ≤ N.dc x y + N.hubDur h y := by
  unfold Network.hubDur
  split_ifs
  · exact (hT.1 x y).2
  · exact (hT.2 x y).2

theorem Flies.arr_of_hub_city {ℓ : Leg n t} (h : Flies N ℓ) (hs : ℓ.src.isHub = true) {x : Fin n}
    (hx : ℓ.dst = .city x) : ℓ.arr = ℓ.dep + N.hubDur ℓ.src x := by
  obtain ⟨τ, hd, ha⟩ := h
  rw [hx] at hd
  rcases hsrc : ℓ.src with _ | z | _ <;> simp_all [Network.duration, Network.hubDur]

theorem Flies.arr_of_city_hub {ℓ : Leg n t} (h : Flies N ℓ) {x : Fin n} (hx : ℓ.src = .city x)
    (hd : ℓ.dst.isHub = true) : ℓ.arr = ℓ.dep + N.hubDur ℓ.dst x := by
  obtain ⟨τ, hdur, ha⟩ := h
  rw [hx] at hdur
  rcases hdst : ℓ.dst with _ | z | _ <;> simp_all [Network.duration, Network.hubDur]

theorem Flies.arr_of_city_city {ℓ : Leg n t} (h : Flies N ℓ) {x y : Fin n}
    (hx : ℓ.src = .city x) (hy : ℓ.dst = .city y) : ℓ.arr = ℓ.dep + N.dc x y := by
  obtain ⟨τ, hdur, ha⟩ := h
  rw [hx, hy] at hdur
  simp_all [Network.duration]

/-- Legs that follow one another through central cities from a hub departure at `σ` arrive in a
city `x` no earlier than `σ + dur(h, x)`: the first and third inequalities of (T). -/
theorem hop_fwd (hT : N.ATriHub2) (hf : ∀ i, Flies N (leg i)) {s ℓ : ι}
    (hs : (leg s).src.isHub = true) (h : Relation.ReflTransGen (Hop leg) s ℓ) :
    ∀ x, (leg ℓ).dst = .city x → (leg s).dep + N.hubDur (leg s).src x ≤ (leg ℓ).arr := by
  induction h with
  | refl =>
    intro x hx
    exact ((hf s).arr_of_hub_city hs hx).ge
  | tail _ hbc ih =>
    intro x hx
    obtain ⟨y, hy₁, hy₂, hy₃⟩ := hbc
    have h₁ := ih y hy₁
    have h₂ := (hf _).arr_of_city_city hy₂ hx
    have h₃ := hT.hubDur_le_fwd (leg s).src y x
    omega

/-- Legs that follow one another through central cities up to a hub arrival at `φ` leave a city
`x` no later than `φ − dur(x, h')`: the second and fourth inequalities of (T). -/
theorem hop_bwd (hT : N.ATriHub2) (hf : ∀ i, Flies N (leg i)) {ℓ e : ι}
    (he : (leg e).dst.isHub = true) (h : Relation.ReflTransGen (Hop leg) ℓ e) :
    ∀ x, (leg ℓ).src = .city x → (leg ℓ).dep + N.hubDur (leg e).dst x ≤ (leg e).arr := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro x hx
    exact ((hf e).arr_of_city_hub hx he).ge
  | head hac _ ih =>
    intro x hx
    obtain ⟨y, hy₁, hy₂, hy₃⟩ := hac
    have h₁ := ih y hy₂
    have h₂ := (hf _).arr_of_city_city hx hy₁
    have h₃ := hT.hubDur_le_bwd (leg e).dst x y
    omega

/-- **Lemma 2.1 (hub times).** Assume (T). Let legs follow one another through central cities,
the first, `s`, leaving a hub `h` at time `σ` and the last, `e`, arriving in a hub `h'` at time
`φ`. For every city `x` they land in, `σ + dur(h, x) + dur(x, h') ≤ φ`. -/
theorem hub_times (hT : N.ATriHub2) (hf : ∀ i, Flies N (leg i)) {s ℓ ℓ' e : ι}
    (hs : (leg s).src.isHub = true) (he : (leg e).dst.isHub = true)
    (h₁ : Relation.ReflTransGen (Hop leg) s ℓ) (hh : Hop leg ℓ ℓ')
    (h₂ : Relation.ReflTransGen (Hop leg) ℓ' e) {x : Fin n} (hx : (leg ℓ).dst = .city x) :
    (leg s).dep + N.hubDur (leg s).src x + N.hubDur (leg e).dst x ≤ (leg e).arr := by
  obtain ⟨y, hy₁, hy₂, hy₃⟩ := hh
  obtain rfl : y = x := Loc.city.inj (hy₁.symm.trans hx)
  have h₃ := hop_fwd hT hf hs h₁ y hx
  have h₄ := hop_bwd hT hf he h₂ y hy₂
  omega

end Bounds

/-! ### Segments -/

namespace LegSys

variable (L : LegSys n t p ι)

/-- The succession through a central city: the next leg of a leg that lands in a central
city. -/
noncomputable def step : ι ≃. ι :=
  pequivOfRel (fun i j => (∃ x, (L.leg i).dst = .city x) ∧ L.succ i = some j)
    (fun _ _ _ h h' => Option.some.inj (h.2.symm.trans h'.2))
    (fun _ _ _ h h' => L.succ.inj h.2 h'.2)

theorem step_eq_some {i j : ι} :
    L.step i = some j ↔ (∃ x, (L.leg i).dst = .city x) ∧ L.succ i = some j :=
  pequivOfRel_eq_some

/-- A leg that leaves a hub: the start of a segment. -/
def IsStart (i : ι) : Prop := (L.leg i).src.isHub = true

/-- A leg that arrives in a hub: the end of a segment. -/
def IsEnd (i : ι) : Prop := (L.leg i).dst.isHub = true

/-- **Segments**: `seg s = e` when `e` is the end of the track of `step` from its source `s`.
Under `LegSys.OK`, `s` leaves a hub and `e` is the next leg of the plane that arrives in a
hub. -/
noncomputable def seg : ι ≃. ι :=
  pequivOfRel (fun s e => L.step.symm s = none ∧ Reach L.step s e ∧ L.step e = none)
    (fun _ _ _ h h' => by
      rcases h.2.1.total_right h'.2.1 with hr | hr
      · exact hr.eq_of_sink h.2.2
      · exact (hr.eq_of_sink h'.2.2).symm)
    (fun _ _ _ h h' => by
      rcases h.2.1.total_left h'.2.1 with hr | hr
      · exact hr.eq_of_source h'.1
      · exact (hr.eq_of_source h.1).symm)

theorem seg_eq_some {s e : ι} :
    L.seg s = some e ↔ L.step.symm s = none ∧ Reach L.step s e ∧ L.step e = none :=
  pequivOfRel_eq_some

open Classical in
/-- The last leg of a passenger: the end of the track of `cnext` from its first leg. -/
noncomputable def last (π : Fin t) : ι :=
  if h : ∃ z, Reach L.cnext (L.first π) z ∧ L.cnext z = none then h.choose else L.first π

variable {L} {N : Network n}

theorem OK.hop_of_step (h : L.OK N) {i j : ι} (hij : L.step i = some j) : Hop L.leg i j := by
  obtain ⟨⟨x, hx⟩, hs⟩ := L.step_eq_some.mp hij
  obtain ⟨hd, ha⟩ := h.succ_ok i j hs
  exact ⟨x, hx, hd.symm.trans hx, ha⟩

theorem OK.reach_step_hop (h : L.OK N) {a b : ι} (hr : Reach L.step a b) :
    Relation.ReflTransGen (Hop L.leg) a b :=
  reflTransGen_mono (fun _ _ => h.hop_of_step) hr

theorem OK.reach_cnext_hop (h : L.OK N) {a b : ι} (hr : Reach L.cnext a b) :
    Relation.ReflTransGen (Hop L.leg) a b :=
  reflTransGen_mono h.cnext_ok hr

/-- A leg has no next leg through a central city iff it arrives in a hub. -/
theorem OK.step_eq_none_iff (h : L.OK N) {e : ι} : L.step e = none ↔ L.IsEnd e := by
  constructor
  · intro he
    by_contra hne
    obtain ⟨x, hx⟩ : ∃ x, (L.leg e).dst = .city x := by
      unfold IsEnd at hne
      rcases hd : (L.leg e).dst with _ | x | _
      · simp [hd] at hne
      · exact ⟨x, rfl⟩
      · simp [hd] at hne
    cases hs : L.succ e with
    | none =>
      have := h.sink e hs
      rw [hx] at this
      cases this
    | some j =>
      rw [L.step_eq_some.mpr ⟨⟨x, hx⟩, hs⟩] at he
      cases he
  · intro he
    rw [Option.eq_none_iff_forall_ne_some]
    intro j hj
    obtain ⟨⟨x, hx⟩, -⟩ := L.step_eq_some.mp hj
    simp [IsEnd, hx] at he

/-- A leg has no previous leg through a central city iff it leaves a hub. -/
theorem OK.step_symm_eq_none_iff (h : L.OK N) {s : ι} : L.step.symm s = none ↔ L.IsStart s := by
  constructor
  · intro hs
    cases hp : L.succ.symm s with
    | none =>
      obtain ⟨k, rfl⟩ := (h.source s).mp hp
      simp [IsStart, h.start_ci k]
    | some i =>
      have hi : L.succ i = some s := L.succ.eq_some_iff.mp hp
      by_contra hne
      obtain ⟨x, hx⟩ : ∃ x, (L.leg s).src = .city x := by
        unfold IsStart at hne
        rcases hd : (L.leg s).src with _ | x | _
        · simp [hd] at hne
        · exact ⟨x, rfl⟩
        · simp [hd] at hne
      have : L.step i = some s := L.step_eq_some.mpr ⟨⟨x, (h.succ_ok i s hi).1.trans hx⟩, hi⟩
      rw [L.step.eq_some_iff.mpr this] at hs
      cases hs
  · intro hs
    rw [Option.eq_none_iff_forall_ne_some]
    intro i hi
    obtain ⟨⟨x, hx⟩, hsucc⟩ := L.step_eq_some.mp (L.step.eq_some_iff.mp hi)
    rw [IsStart, ← (h.succ_ok i s hsucc).1, hx] at hs
    simp at hs

theorem OK.seg_isStart (h : L.OK N) {s e : ι} (hse : L.seg s = some e) : L.IsStart s :=
  h.step_symm_eq_none_iff.mp (L.seg_eq_some.mp hse).1

theorem OK.seg_isEnd (h : L.OK N) {s e : ι} (hse : L.seg s = some e) : L.IsEnd e :=
  h.step_eq_none_iff.mp (L.seg_eq_some.mp hse).2.2

/-- A leg lies in at most one segment. -/
theorem OK.seg_start_unique (h : L.OK N) {s s' ℓ : ι} (hs : L.IsStart s) (hs' : L.IsStart s')
    (h₁ : Reach L.step s ℓ) (h₂ : Reach L.step s' ℓ) : s = s' := by
  rcases h₁.total_left h₂ with hr | hr
  · exact hr.eq_of_source (h.step_symm_eq_none_iff.mpr hs')
  · exact (hr.eq_of_source (h.step_symm_eq_none_iff.mpr hs)).symm

/-- A leg of the segment of `s` that arrives in a hub is its end. -/
theorem OK.seg_of_reach (h : L.OK N) {s e : ι} (hs : L.IsStart s) (hr : Reach L.step s e)
    (he : L.IsEnd e) : L.seg s = some e :=
  L.seg_eq_some.mpr ⟨h.step_symm_eq_none_iff.mpr hs, hr, h.step_eq_none_iff.mpr he⟩

/-- A leg of the segment of `s` reaches its end. -/
theorem reach_seg_of_reach {s e ℓ : ι} (hse : L.seg s = some e) (hℓ : Reach L.step s ℓ) :
    Reach L.step ℓ e := by
  obtain ⟨-, hr, hsink⟩ := L.seg_eq_some.mp hse
  rcases hℓ.total_right hr with h' | h'
  · exact h'
  · obtain rfl := h'.eq_of_sink hsink
    exact .refl

variable [Fintype ι]

/-- Every leg that leaves a hub is the start of a segment. -/
theorem OK.exists_seg (h : L.OK N) {s : ι} (hs : L.IsStart s) : ∃ e, L.seg s = some e := by
  have hsrc := h.step_symm_eq_none_iff.mpr hs
  obtain ⟨e, hr, he⟩ := (onTrack_of_source hsrc).exists_sink
  exact ⟨e, L.seg_eq_some.mpr ⟨hsrc, hr, he⟩⟩

/-- Every leg that arrives in a hub is the end of a segment. -/
theorem OK.exists_seg_symm (h : L.OK N) {e : ι} (he : L.IsEnd e) : ∃ s, L.seg s = some e := by
  have hsink : L.step e = none := h.step_eq_none_iff.mpr he
  obtain ⟨s, hr, hs⟩ := (onTrack_of_source (f := L.step.symm) (a := e) hsink).exists_sink
  exact ⟨s, L.seg_eq_some.mpr ⟨hs, reach_symm.mp hr, hsink⟩⟩

omit [Fintype ι] in
/-- **Lemma 2.1(a).** Assume (T). A segment from `s`, leaving a hub `h`, to `e`, arriving in a
hub `h'`, has `σ(s) + dur(h, x) + dur(x, h') ≤ φ(e)` for every city `x` it lands in. -/
theorem OK.seg_bound (h : L.OK N) (hT : N.ATriHub2) {s e ℓ : ι} (hse : L.seg s = some e)
    (hℓ : Reach L.step s ℓ) {x : Fin n} (hx : (L.leg ℓ).dst = .city x) :
    (L.leg s).dep + N.hubDur (L.leg s).src x + N.hubDur (L.leg e).dst x ≤ (L.leg e).arr := by
  have hℓe := L.reach_seg_of_reach hse hℓ
  have hne : ℓ ≠ e := by
    rintro rfl
    have := h.seg_isEnd hse
    simp [IsEnd, hx] at this
  obtain ⟨ℓ', hℓ', hr'⟩ := hℓe.exists_succ hne
  exact hub_times hT h.flies (h.seg_isStart hse) (h.seg_isEnd hse) (h.reach_step_hop hℓ)
    (h.hop_of_step hℓ') (h.reach_step_hop hr') hx

omit [Fintype ι] in
/-- A segment lands in a central city: its first leg does. -/
theorem OK.exists_dst_of_isStart (h : L.OK N) {s : ι} (hs : L.IsStart s) :
    ∃ x, (L.leg s).dst = .city x :=
  (h.flies s).dst_city_of_src_isHub hs

omit [Fintype ι] in
/-- A segment ends no earlier than it starts. -/
theorem OK.seg_dep_le_arr (h : L.OK N) (hT : N.ATriHub2) {s e : ι} (hse : L.seg s = some e) :
    (L.leg s).dep ≤ (L.leg e).arr := by
  obtain ⟨x, hx⟩ := h.exists_dst_of_isStart (h.seg_isStart hse)
  have := h.seg_bound hT hse .refl hx
  omega

/-! ### Chains -/

omit [Fintype ι] in
/-- The first leg of a passenger is the next leg of no leg. -/
theorem OK.cnext_symm_first (h : L.OK N) (π : Fin t) : L.cnext.symm (L.first π) = none := by
  rw [Option.eq_none_iff_forall_ne_some]
  intro j hj
  obtain ⟨x, -, hx, -⟩ := h.cnext_ok j _ (L.cnext.eq_some_iff.mp hj)
  rw [h.first_ci π] at hx
  cases hx

/-- The last leg of a passenger is reached from its first leg along its chain, has no next leg,
and arrives in `C_G`. -/
theorem OK.last_spec (h : L.OK N) (π : Fin t) :
    Reach L.cnext (L.first π) (L.last π) ∧ L.cnext (L.last π) = none ∧
      (L.leg (L.last π)).dst = .cg := by
  have hex := (onTrack_of_source (h.cnext_symm_first π)).exists_sink
  have hl : L.last π = hex.choose := by simp only [last, hex, ↓reduceDIte]
  obtain ⟨hr, hn⟩ := hex.choose_spec
  rw [hl]
  refine ⟨hr, hn, h.chain_end _ ?_ hn⟩
  rcases hr.cases_tail with he | ⟨c, -, hc⟩
  · exact Or.inl ⟨π, he.symm⟩
  · exact Or.inr ⟨c, hc⟩

omit [Fintype ι] in
/-- A leg lies in the chain of at most one passenger. -/
theorem OK.pax_unique (h : L.OK N) {π π' : Fin t} {ℓ : ι} (h₁ : Reach L.cnext (L.first π) ℓ)
    (h₂ : Reach L.cnext (L.first π') ℓ) : π = π' := by
  rcases h₁.total_left h₂ with hr | hr
  · exact h.first_inj (hr.eq_of_source (h.cnext_symm_first π'))
  · exact h.first_inj (hr.eq_of_source (h.cnext_symm_first π)).symm

theorem OK.last_inj (h : L.OK N) : Function.Injective L.last := fun π π' he =>
  h.pax_unique (h.last_spec π).1 (he ▸ (h.last_spec π').1)

/-- A leg of the chain of `π` reaches its last leg. -/
theorem OK.reach_last (h : L.OK N) {π : Fin t} {ℓ : ι} (hℓ : Reach L.cnext (L.first π) ℓ) :
    Reach L.cnext ℓ (L.last π) := by
  obtain ⟨hr, hn, -⟩ := h.last_spec π
  rcases hℓ.total_right hr with h' | h'
  · exact h'
  · obtain rfl := h'.eq_of_sink hn
    exact .refl

/-- **Lemma 2.1(b).** Assume (T). The chain of a passenger, whose first leg leaves `C_I` at `σ`
and whose last leg arrives in `C_G` at `φ`, has `σ + d_x + d̄_x ≤ φ` for every city `x` it lands
in. -/
theorem OK.chain_bound (h : L.OK N) (hT : N.ATriHub2) {π : Fin t} {ℓ : ι}
    (hℓ : Reach L.cnext (L.first π) ℓ) {x : Fin n} (hx : (L.leg ℓ).dst = .city x) :
    (L.leg (L.first π)).dep + N.d x + N.dbar x ≤ (L.leg (L.last π)).arr := by
  obtain ⟨-, -, hcg⟩ := h.last_spec π
  have hℓe := h.reach_last hℓ
  have hne : ℓ ≠ L.last π := by
    intro he
    rw [he, hcg] at hx
    cases hx
  obtain ⟨ℓ', hℓ', hr'⟩ := hℓe.exists_succ hne
  have := hub_times hT h.flies (by simp [h.first_ci π]) (by simp [hcg]) (h.reach_cnext_hop hℓ)
    (h.cnext_ok _ _ hℓ') (h.reach_cnext_hop hr') hx
  simpa [h.first_ci π, hcg] using this

end LegSys

end ZenoFront
