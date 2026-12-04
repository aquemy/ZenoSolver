/-
Copyright (c) 2026 Hother. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ZenoFront.Bounds.LagrangianBound
public import Std.Data.HashMap

/-!
# The `balanced` bound of format v2

`BalancedRoles` in `src/zeno/roles.cpp` computes the least cost of a balanced role configuration
on `p` planes with `s` landings and role loads at most `T`, by a DP over the planes whose state is
the imbalance vector (drop-offs minus pick-ups so far, per city) and the number of landings. This
file computes the same program and proves the direction the checker needs: its value is at most
the cost of every such configuration (`BalData.value_le_totalCost`).

* A plane's option is its imbalance `δ` (drop-offs `δ⁺`, pick-ups `δ⁻`) and an odd number `r` of
  crossings, of cost `c(δ⁺) + c(δ⁻) + G_fill[r][T − 2d(δ⁺) − 2d̄(δ⁻)]`. A drop-off and a pick-up
  at the same city of one plane weigh and cost exactly two crossings there, so they are counted
  as crossings (`planeOpt`).
* With `N` the number of links left after that, `2N + p ≤ s`, so `N ≤ t − p`; every plane has
  `‖δ‖₁ ≤ N` and every prefix of planes has imbalance `‖v‖₁ ≤ N`, by the balance
  (`norm_delta_le`, `norm_prefix_le`). So restricting options and states to norm `≤ t − p`
  loses no configuration.
* The layers are hash maps from states to the least cost found; the invariant is that a layer
  holds every prefix state of the configuration at a cost no larger than the prefix's
  (`layers_dominate`).
* The checker runs the program pruned at the gap's target `t` (`valueBelow`): only states cheaper
  than `t` are kept, which loses no configuration cheaper than `t` (`layersBelow_dominate`). There
  a state is packed into one number (`packKey`: the landings as the lowest digit, then the
  coordinates shifted by `links` in base `2 · links + 1`), so a layer maps numbers to numbers, and
  every option's cost, landings and crossings are computed once (`balOpts`). A packed state decodes
  to itself because its coordinates are bounded by its norm (`unpack_packKey`).
* Only the balanced state of the last layer is read, so that layer is never built: from a state
  `(v, j)` the last plane has imbalance `−v` and `s − j − |v|` crossings, one lookup of `G`
  (`lastMove`, `valueBelow_le_planes`).
-/

@[expose] public section

namespace ZenoFront

open Finset

variable {n p : ℕ}

/-! ### Vectors as lists -/

/-- Coordinate `i` of a vector stored as a list (`0` beyond its end). -/
def coord (l : List ℤ) (i : Fin n) : ℤ := l.getD i.val 0

/-- The `ℓ¹` norm of a vector stored as a list. -/
def vecNorm (l : List ℤ) : ℕ := (l.map Int.natAbs).sum

theorem coord_ofFn (f : Fin n → ℤ) (i : Fin n) : coord (List.ofFn f) i = f i := by
  simp [coord, List.getD_eq_getElem?_getD]

theorem vecNorm_ofFn (f : Fin n → ℤ) : vecNorm (List.ofFn f) = ∑ i, (f i).natAbs := by
  simp [vecNorm, List.sum_ofFn]

/-- All vectors of length `k` and norm at most `left`. -/
def enumVecs : ℕ → ℕ → List (List ℤ)
  | 0, _ => [[]]
  | k + 1, left => (List.range (2 * left + 1)).flatMap fun (a : ℕ) =>
      let v : ℤ := (a : ℤ) - (left : ℤ)
      (enumVecs k (left - v.natAbs)).map (v :: ·)

theorem mem_enumVecs : ∀ (k left : ℕ) (l : List ℤ), l.length = k → vecNorm l ≤ left →
    l ∈ enumVecs k left
  | 0, _, l, hl, _ => by simp [List.length_eq_zero_iff.mp hl, enumVecs]
  | k + 1, left, l, hl, hn => by
    obtain ⟨x, l', rfl⟩ : ∃ x l', l = x :: l' := by
      cases l with
      | nil => simp at hl
      | cons x l' => exact ⟨x, l', rfl⟩
    simp only [vecNorm, List.map_cons, List.sum_cons] at hn
    have hx : x.natAbs ≤ left := by omega
    have hx' : -(left : ℤ) ≤ x ∧ x ≤ left := by
      rcases Int.natAbs_eq x with h | h <;> constructor <;> omega
    have hv : (((x + left).toNat : ℕ) : ℤ) - left = x := by omega
    have hrest : vecNorm l' ≤ left - x.natAbs := by
      simp only [vecNorm]
      generalize x.natAbs = a at hn hx ⊢
      omega
    have h1 := hx'.1
    have h2 := hx'.2
    unfold enumVecs
    refine List.mem_flatMap.mpr ⟨(x + left).toNat, List.mem_range.mpr
      (show (x + left).toNat < 2 * left + 1 by omega), ?_⟩
    show x :: l' ∈ (enumVecs k (left - ((((x + left).toNat : ℕ) : ℤ) - left).natAbs)).map
      (((((x + left).toNat : ℕ) : ℤ) - left) :: ·)
    rw [hv]
    exact List.mem_map.mpr ⟨l', mem_enumVecs k _ l' (by simpa using hl) hrest, rfl⟩

/-! ### The program -/

/-- The landings of an imbalance. -/
def optSize (δ : List ℤ) : ℕ := ∑ i : Fin n, (coord δ i).natAbs

/-- The data of the program at one level: drop-off and pick-up weights (scaled, `2d` and `2d̄`),
costs, the crossing table `G` (`G r τ`: `r` crossings within `τ`), the level `T`, the bound
`links = t − p` on norms, and the number `s` of landings. -/
structure BalData (n : ℕ) where
  dW : Fin n → ℕ
  pW : Fin n → ℕ
  c : Fin n → ℕ
  G : ℕ → ℕ → WithTop ℕ
  T : ℕ
  links : ℕ
  s : ℕ

/-- A state: the imbalance vector and the number of landings so far. -/
abbrev BKey := List ℤ × ℕ

/-- Insert a state, keeping the smaller cost. -/
@[inline] def insertMin {κ β : Type} [BEq κ] [Hashable κ] [LinearOrder β] (m : Std.HashMap κ β)
    (k : κ) (c : β) : Std.HashMap κ β :=
  match m[k]? with
  | some c₀ => if c < c₀ then m.insert k c else m
  | none => m.insert k c

/-! ### States packed into one number -/

/-- A vector whose coordinates lie in `[-L, L]`, as the number whose digits in base `2L + 1`
(lowest first) are the coordinates shifted by `L`. -/
def packVec (L : ℕ) : List ℤ → ℕ
  | [] => 0
  | x :: l => (x + L).toNat + (2 * L + 1) * packVec L l

/-- The first `k` digits of `m` in base `2L + 1`, shifted back by `L`: the inverse of `packVec`
(`unpackVec_packVec`). -/
def unpackVec (L : ℕ) : ℕ → ℕ → List ℤ
  | 0, _ => []
  | k + 1, m => (((m % (2 * L + 1) : ℕ) : ℤ) - L) :: unpackVec L k (m / (2 * L + 1))

theorem natAbs_le_vecNorm : ∀ {l : List ℤ} {x : ℤ}, x ∈ l → x.natAbs ≤ vecNorm l
  | y :: l, x, h => by
    have ih : x ∈ l → x.natAbs ≤ vecNorm l := natAbs_le_vecNorm
    simp only [vecNorm, List.map_cons, List.sum_cons] at ih ⊢
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := ih h
      omega

theorem unpackVec_packVec (L : ℕ) : ∀ (l : List ℤ), (∀ x ∈ l, x.natAbs ≤ L) →
    unpackVec L l.length (packVec L l) = l
  | [], _ => rfl
  | x :: l, h => by
    have hx := h x List.mem_cons_self
    have hl := unpackVec_packVec L l fun y hy => h y (List.mem_cons_of_mem _ hy)
    have hb : -(L : ℤ) ≤ x ∧ x ≤ L := by
      rcases Int.natAbs_eq x with e | e <;> constructor <;> omega
    have hd : (x + L).toNat < 2 * L + 1 := by omega
    simp only [List.length_cons, packVec, unpackVec]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd,
      Nat.add_mul_div_left _ _ (by omega : 0 < 2 * L + 1), Nat.div_eq_of_lt hd, zero_add, hl]
    congr 1
    omega

/-- `vecNorm (List.zipWith (· + ·) v δ)`, without building the sum (`normAdd_eq`). -/
def normAdd : List ℤ → List ℤ → ℕ
  | x :: v, y :: δ => (x + y).natAbs + normAdd v δ
  | _, _ => 0

/-- `packVec L (List.zipWith (· + ·) v δ)`, without building the sum (`packAdd_eq`). -/
def packAdd (L : ℕ) : List ℤ → List ℤ → ℕ
  | x :: v, y :: δ => (x + y + L).toNat + (2 * L + 1) * packAdd L v δ
  | _, _ => 0

theorem normAdd_eq : ∀ v δ : List ℤ, normAdd v δ = vecNorm (List.zipWith (· + ·) v δ)
  | [], _ => by simp [normAdd, vecNorm]
  | _ :: _, [] => by simp [normAdd, vecNorm]
  | x :: v, y :: δ => by
    have ih := normAdd_eq v δ
    simp only [vecNorm] at ih
    simp [normAdd, vecNorm, ih]

theorem packAdd_eq (L : ℕ) : ∀ v δ : List ℤ, packAdd L v δ = packVec L (List.zipWith (· + ·) v δ)
  | [], _ => by simp [packAdd, packVec]
  | _ :: _, [] => by simp [packAdd, packVec]
  | x :: v, y :: δ => by simp [packAdd, packVec, packAdd_eq L v δ]

theorem zipWith_add_ofFn (f g : Fin n → ℤ) :
    List.zipWith (· + ·) (List.ofFn f) (List.ofFn g) = List.ofFn fun i => f i + g i :=
  List.ext_getElem (by simp) fun i h₁ h₂ => by simp

/-- `a < t`, decided without building `(a : WithTop ℕ)`. -/
def ltTop (a : ℕ) : WithTop ℕ → Bool
  | none => true
  | some b => decide (a < b)

theorem ltTop_iff (a : ℕ) (t : WithTop ℕ) : ltTop a t = true ↔ (a : WithTop ℕ) < t := by
  induction t using WithTop.recTopCoe with
  | top => exact ⟨fun _ => WithTop.coe_lt_top a, fun _ => rfl⟩
  | coe b =>
    show decide (a < b) = true ↔ _
    simp

/-- An option of the program with what a step needs of it, computed once: its imbalance, its
landing cost, its landings, and the crossings `(r, G r (T − load))` that fit beside it. -/
structure BalOpt where
  δ : List ℤ
  cost : ℕ
  size : ℕ
  cross : List (ℕ × ℕ)

namespace BalData

variable (D : BalData n)

/-- The weight of an imbalance: `2d` per drop-off, `2d̄` per pick-up. -/
def optLoad (δ : List ℤ) : ℕ :=
  ∑ i : Fin n, if 0 < coord δ i then D.dW i * (coord δ i).toNat else D.pW i * (-coord δ i).toNat

/-- The landing cost of an imbalance. -/
def optCost (δ : List ℤ) : ℕ := ∑ i : Fin n, D.c i * (coord δ i).natAbs


/-- The plane imbalances: norm at most `links`, weight at most `T`. -/
def options : List (List ℤ) := (enumVecs n D.links).filter fun δ => decide (D.optLoad δ ≤ D.T)

/-- The odd numbers `1, 3, …` up to `s`. -/
def oddUpTo (s : ℕ) : List ℕ := (List.range ((s + 1) / 2)).map fun k => 2 * k + 1

/-- The successors of the states of `m`. -/
def candidates (opts : List (List ℤ)) (m : Std.HashMap BKey (WithTop ℕ)) :
    List (BKey × WithTop ℕ) :=
  m.toList.flatMap fun x =>
    opts.flatMap fun δ =>
      let v' := List.ofFn fun i : Fin n => coord x.1.1 i + coord δ i
      if vecNorm v' ≤ D.links then
        (oddUpTo D.s).filterMap fun r =>
          let j' := x.1.2 + optSize (n := n) δ + r
          let g := D.G r (D.T - D.optLoad δ)
          if j' ≤ D.s ∧ g ≠ ⊤ then some ((v', j'), x.2 + (D.optCost δ : WithTop ℕ) + g) else none
      else []

/-- One layer from the previous one. -/
def step (opts : List (List ℤ)) (m : Std.HashMap BKey (WithTop ℕ)) :
    Std.HashMap BKey (WithTop ℕ) :=
  (D.candidates opts m).foldl (fun acc x => insertMin acc x.1 x.2) ∅

/-- The zero vector. -/
def zeroVec (n : ℕ) : List ℤ := List.ofFn fun _ : Fin n => (0 : ℤ)

/-- The layers `0, …, q`. -/
def layers (opts : List (List ℤ)) : ℕ → Std.HashMap BKey (WithTop ℕ)
  | 0 => (∅ : Std.HashMap BKey (WithTop ℕ)).insert (zeroVec n, 0) 0
  | q + 1 => D.step opts (layers opts q)

/-- The value of the program for `p` planes: the cost of the final state (balanced, `s`
landings). -/
def value (p : ℕ) : WithTop ℕ :=
  ((D.layers D.options p)[(zeroVec n, D.s)]?).getD ⊤

/-- A state `(v, j)` packed into one number: `j` is its lowest digit, in base `s + 1`, and the
vector's packing (`packVec`) the rest. A layer is then a map from numbers to numbers: no list to
build, hash and compare per state. -/
def packKey (v : List ℤ) (j : ℕ) : ℕ := j + (D.s + 1) * packVec D.links v

/-- The crossings that fit beside an imbalance of weight `w`: the odd `r ≤ s` with
`G r (T − w)` finite, with that value. -/
def crossings (w : ℕ) : List (ℕ × ℕ) :=
  (oddUpTo D.s).filterMap fun r =>
    match D.G r (D.T - w) with
    | some g => some (r, g)
    | none => none

/-- The options, with their costs, landings and crossings computed once. -/
def balOpts : List BalOpt :=
  D.options.map fun δ => ⟨δ, D.optCost δ, optSize (n := n) δ, D.crossings (D.optLoad δ)⟩

/-- The successors cheaper than `t` of the packed states of `m`. An option is expanded only when
the state's cost plus the option's is below `t` (its crossings only add to it); the successor's
norm and packing come from the state and the option directly (`normAdd`, `packAdd`), so no vector
is built per successor. -/
def candidatesBelow (t : WithTop ℕ) (opts : List BalOpt) (m : Std.HashMap ℕ ℕ) :
    List (ℕ × ℕ) :=
  m.toList.flatMap fun x =>
    let v := unpackVec D.links n (x.1 / (D.s + 1))
    let j := x.1 % (D.s + 1)
    opts.flatMap fun o =>
      if ltTop (x.2 + o.cost) t then
        if normAdd v o.δ ≤ D.links then
          let pv := packAdd D.links v o.δ
          o.cross.filterMap fun y =>
            if j + o.size + y.1 ≤ D.s ∧ ltTop (x.2 + o.cost + y.2) t then
              some (j + o.size + y.1 + (D.s + 1) * pv, x.2 + o.cost + y.2)
            else none
        else []
      else []

/-- One layer from the previous one, keeping only the states cheaper than `t`: a checker that
only needs to know whether some configuration costs less than `t` explores far fewer states. The
candidates are inserted as they are found, never listed (`stepBelow_eq`). -/
def stepBelow (t : WithTop ℕ) (opts : List BalOpt) (m : Std.HashMap ℕ ℕ) : Std.HashMap ℕ ℕ :=
  m.fold (init := ∅) fun acc k c =>
    let v := unpackVec D.links n (k / (D.s + 1))
    let j := k % (D.s + 1)
    opts.foldl (init := acc) fun acc o =>
      if ltTop (c + o.cost) t then
        if normAdd v o.δ ≤ D.links then
          let pv := packAdd D.links v o.δ
          o.cross.foldl (init := acc) fun acc y =>
            if j + o.size + y.1 ≤ D.s ∧ ltTop (c + o.cost + y.2) t then
              insertMin acc (j + o.size + y.1 + (D.s + 1) * pv) (c + o.cost + y.2)
            else acc
        else acc
      else acc

/-- The layers `0, …, q` of the program pruned at `t`, on packed states. -/
def layersBelow (t : WithTop ℕ) (opts : List BalOpt) : ℕ → Std.HashMap ℕ ℕ
  | 0 => (∅ : Std.HashMap ℕ ℕ).insert (D.packKey (zeroVec n) 0) 0
  | q + 1 => D.stepBelow t opts (layersBelow t opts q)

/-- The cost of a last plane from the packed state `k` of cost `c`. The last plane must bring the
imbalance back to zero and the landings to `s`: its imbalance is `−v` and it crosses
`s − j − |v|` times, so one lookup of `G` replaces a pass over the options. `⊤` when that plane is
not an option of the program. -/
def lastMove (k c : ℕ) : WithTop ℕ :=
  let δ := (unpackVec D.links n (k / (D.s + 1))).map (- ·)
  let j := k % (D.s + 1)
  let w := D.optLoad δ
  let r := D.s - j - optSize (n := n) δ
  if j + optSize (n := n) δ ≤ D.s ∧ w ≤ D.T ∧ r % 2 = 1 then
    match D.G r (D.T - w) with
    | some g => ((c + D.optCost δ + g : ℕ) : WithTop ℕ)
    | none => ⊤
  else ⊤

/-- The value of the program pruned at `t` for `p` planes: at most the cost of every balanced
configuration cheaper than `t` (`BalData.valueBelow_le_totalCost`), `⊤` when none is. The last
layer is never built: only its balanced state is read, and each state of the layer before reaches
it by one move (`lastMove`). -/
def valueBelow (t : WithTop ℕ) : ℕ → WithTop ℕ
  | 0 =>
    match (D.layersBelow t D.balOpts 0)[D.packKey (zeroVec n) D.s]? with
    | some c => (c : WithTop ℕ)
    | none => ⊤
  | p + 1 => (D.layersBelow t D.balOpts p).fold (init := ⊤) fun best k c => min best (D.lastMove k c)

end BalData

/-! ### The layers dominate the configuration's prefixes -/

section InsertMin

variable {κ β : Type} [BEq κ] [Hashable κ] [LawfulBEq κ] [LinearOrder β]

theorem insertMin_self (m : Std.HashMap κ β) (k : κ) (c : β) :
    ∃ c', (insertMin m k c)[k]? = some c' ∧ c' ≤ c ∧ ∀ c₀, m[k]? = some c₀ → c' ≤ c₀ := by
  unfold insertMin
  cases h : m[k]? with
  | none => exact ⟨c, by simp, le_rfl, fun c₀ h₀ => by simp at h₀⟩
  | some c₀ =>
    simp only
    split_ifs with hc
    · exact ⟨c, by simp, le_rfl, fun c₁ h₁ => by
        simp only [Option.some.injEq] at h₁; subst h₁; exact hc.le⟩
    · exact ⟨c₀, h, not_lt.mp hc, fun c₁ h₁ => by simp at h₁; rw [h₁]⟩

theorem insertMin_other (m : Std.HashMap κ β) {k k' : κ} (c : β)
    (h : k ≠ k') : (insertMin m k c)[k']? = m[k']? := by
  unfold insertMin
  have hb : (k == k') = false := by simpa using h
  cases m[k]? with
  | none => simp [Std.HashMap.getElem?_insert, hb]
  | some c₀ =>
    simp only
    split_ifs
    · simp [Std.HashMap.getElem?_insert, hb]
    · rfl

/-- Folding `insertMin` keeps every inserted state, at a cost no larger. -/
theorem foldl_insertMin : ∀ (L : List (κ × β)) (m : Std.HashMap κ β),
    (∀ x ∈ L, ∃ c', (L.foldl (fun acc x => insertMin acc x.1 x.2) m)[x.1]? = some c' ∧
      c' ≤ x.2) ∧
    ∀ (k : κ) (c₀ : β), m[k]? = some c₀ →
      ∃ c', (L.foldl (fun acc x => insertMin acc x.1 x.2) m)[k]? = some c' ∧ c' ≤ c₀
  | [], m => ⟨by simp, fun k c₀ h => ⟨c₀, h, le_rfl⟩⟩
  | y :: L, m => by
    obtain ⟨ih₁, ih₂⟩ := foldl_insertMin L (insertMin m y.1 y.2)
    simp only [List.foldl_cons]
    refine ⟨fun x hx => ?_, fun k c₀ hk => ?_⟩
    · rcases List.mem_cons.mp hx with rfl | hx
      · obtain ⟨c', hc', hle, -⟩ := insertMin_self m x.1 x.2
        obtain ⟨c'', hc'', hle'⟩ := ih₂ x.1 c' hc'
        exact ⟨c'', hc'', hle'.trans hle⟩
      · exact ih₁ x hx
    · by_cases hky : y.1 = k
      · subst hky
        obtain ⟨c', hc', -, hle⟩ := insertMin_self m y.1 y.2
        obtain ⟨c'', hc'', hle'⟩ := ih₂ y.1 c' hc'
        exact ⟨c'', hc'', hle'.trans (hle c₀ hk)⟩
      · exact ih₂ k c₀ (by rw [insertMin_other m y.2 hky]; exact hk)

end InsertMin

/-- A plane of a configuration, as the program sees it: its imbalance, its number of crossings,
and an upper bound on its cost. -/
structure PlaneOpt (n : ℕ) where
  δ : Fin n → ℤ
  r : ℕ
  cost : ℕ

namespace BalData

variable (D : BalData n)

/-- The conditions on one plane: an option of the program whose cost is at most the plane's. -/
def PlaneOK (x : PlaneOpt n) : Prop :=
  List.ofFn x.δ ∈ D.options ∧ x.r ∈ oddUpTo D.s ∧ D.G x.r (D.T - D.optLoad (List.ofFn x.δ)) ≠ ⊤ ∧
    (D.optCost (List.ofFn x.δ) : WithTop ℕ) + D.G x.r (D.T - D.optLoad (List.ofFn x.δ)) ≤
      (x.cost : WithTop ℕ)

/-- The imbalance of a list of planes. -/
def sumδ (l : List (PlaneOpt n)) (i : Fin n) : ℤ := (l.map fun x => x.δ i).sum

/-- The landings of a list of planes. -/
def sumJ (l : List (PlaneOpt n)) : ℕ :=
  (l.map fun x => optSize (n := n) (List.ofFn x.δ) + x.r).sum


/-- **The layers dominate the prefixes**: after `q` planes, the layer holds the prefix's state at
a cost no larger than the prefix's, if every prefix state has norm at most `links` and at most
`s` landings. -/
theorem layers_dominate (ps : List (PlaneOpt n)) (hps : ∀ x ∈ ps, D.PlaneOK x)
    (hnorm : ∀ q ≤ ps.length, vecNorm (List.ofFn (sumδ (ps.take q))) ≤ D.links)
    (hj : sumJ ps ≤ D.s) :
    ∀ q ≤ ps.length, ∃ c', (D.layers D.options q)[(List.ofFn (sumδ (ps.take q)),
      sumJ (ps.take q))]? = some c' ∧ c' ≤ (((ps.take q).map PlaneOpt.cost).sum : WithTop ℕ)
  | 0, _ => by
    refine ⟨0, ?_, by simp⟩
    have h0 : List.ofFn (sumδ (ps.take 0)) = zeroVec n := by
      simp only [List.take_zero, zeroVec]
      rfl
    have hj0 : sumJ (ps.take 0) = 0 := by simp [sumJ]
    rw [h0, hj0]
    simp [layers]
  | q + 1, hq => by
    obtain ⟨c', hc', hle⟩ := layers_dominate ps hps hnorm hj q (by omega)
    set x := ps[q]'(by omega) with hx
    have htake : ps.take (q + 1) = ps.take q ++ [x] := List.take_succ_eq_append_getElem (by omega)
    obtain ⟨hopt, hr, hG, hcost⟩ := hps x (List.getElem_mem _)
    have hjq : sumJ (ps.take (q + 1)) ≤ D.s := by
      refine le_trans ?_ hj
      have := List.take_append_drop (q + 1) ps
      conv_rhs => rw [← this]
      simp only [sumJ, List.map_append, List.sum_append]
      omega
    -- The candidate built from the prefix state and plane `x`.
    have hmem : ((List.ofFn (sumδ (ps.take (q + 1))), sumJ (ps.take (q + 1))),
        c' + (D.optCost (List.ofFn x.δ) : WithTop ℕ) +
          D.G x.r (D.T - D.optLoad (List.ofFn x.δ))) ∈ D.candidates D.options
          (D.layers D.options q) := by
      simp only [candidates, List.mem_flatMap]
      refine ⟨((List.ofFn (sumδ (ps.take q)), sumJ (ps.take q)), c'),
        Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hc', List.ofFn x.δ, hopt, ?_⟩
      have hv : (List.ofFn fun i : Fin n => coord (List.ofFn (sumδ (ps.take q))) i +
          coord (List.ofFn x.δ) i) = List.ofFn (sumδ (ps.take (q + 1))) := by
        congr 1
        funext i
        simp [coord_ofFn, htake, sumδ]
      simp only [hv, ite_eq_left (hnorm (q + 1) hq)]
      refine List.mem_filterMap.mpr ⟨x.r, hr, ?_⟩
      have hj' : sumJ (ps.take q) + optSize (n := n) (List.ofFn x.δ) + x.r =
          sumJ (ps.take (q + 1)) := by
        simp only [sumJ, htake, List.map_append, List.sum_append, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil]
        omega
      simp only [hj']
      rw [ite_eq_left ⟨hjq, hG⟩]
    obtain ⟨hdom, -⟩ := foldl_insertMin (D.candidates D.options (D.layers D.options q)) ∅
    obtain ⟨c₃, h₃, hle₃⟩ := hdom _ hmem
    refine ⟨c₃, h₃, hle₃.trans ?_⟩
    rw [htake, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, Nat.cast_add, add_assoc]
    exact add_le_add hle hcost

end BalData


/-! ### From a role configuration to plane options -/

theorem card_eq_sum_count (M : Multiset (Fin n)) : M.card = ∑ i, M.count i := by
  rw [← Multiset.toFinset_sum_count_eq]
  exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by
    simpa using hi

theorem load_eq_sum_count (f : Fin n → ℕ) (M : Multiset (Fin n)) :
    load f M = ∑ i, f i * M.count i := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih =>
    rw [load_cons, ih]
    simp only [Multiset.count_cons, mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    omega

theorem sum_take_le (l : List ℕ) (q : ℕ) : (l.take q).sum ≤ l.sum := by
  have h := List.take_append_drop q l
  calc (l.take q).sum ≤ (l.take q).sum + (l.drop q).sum := Nat.le_add_right _ _
    _ = l.sum := by rw [← List.sum_append, h]

theorem sum_map_sub_eq : ∀ (P : List (ℕ × ℕ)),
    (P.map fun x => (x.1 : ℤ) - x.2).sum = ((P.map Prod.fst).sum : ℤ) - (P.map Prod.snd).sum
  | [] => by simp
  | x :: P => by
    simp only [List.map_cons, List.sum_cons, sum_map_sub_eq P]
    push_cast
    ring

/-- The fused step inserts exactly the candidates, in order. -/
theorem BalData.stepBelow_eq (D : BalData n) (t : WithTop ℕ) (opts : List BalOpt)
    (m : Std.HashMap ℕ ℕ) :
    D.stepBelow t opts m =
      (D.candidatesBelow t opts m).foldl (fun acc x => insertMin acc x.1 x.2) ∅ := by
  simp only [BalData.stepBelow, BalData.candidatesBelow, Std.HashMap.fold_eq_foldl_toList,
    List.foldl_flatMap]
  congr 1
  funext acc x
  congr 1
  funext acc o
  split_ifs
  · rw [List.foldl_filterMap]
    congr 1
    funext acc y
    split_ifs <;> rfl
  · rfl
  · rfl

/-- A packed state decodes to itself. -/
theorem BalData.unpack_packKey (D : BalData n) {v : List ℤ} {j : ℕ} (hv : v.length = n)
    (hb : vecNorm v ≤ D.links) (hj : j ≤ D.s) :
    unpackVec D.links n (D.packKey v j / (D.s + 1)) = v ∧ D.packKey v j % (D.s + 1) = j := by
  have hjs : j < D.s + 1 := Nat.lt_succ_of_le hj
  unfold BalData.packKey
  rw [Nat.add_mul_div_left _ _ (Nat.succ_pos _), Nat.div_eq_of_lt hjs, zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hjs]
  refine ⟨?_, rfl⟩
  have h := unpackVec_packVec D.links v fun x hx => (natAbs_le_vecNorm hx).trans hb
  rwa [hv] at h

/-- **The pruned layers dominate the prefixes** of every configuration cheaper than `t`: after `q`
planes, the layer holds the prefix's packed state at a cost no larger than the prefix's, since
costs only grow along a configuration, so every prefix of it is cheaper than `t` too and survives
the pruning. -/
theorem BalData.layersBelow_dominate (D : BalData n) (t : WithTop ℕ) (ps : List (PlaneOpt n))
    (hps : ∀ x ∈ ps, D.PlaneOK x)
    (hnorm : ∀ q ≤ ps.length, vecNorm (List.ofFn (BalData.sumδ (ps.take q))) ≤ D.links)
    (hj : BalData.sumJ ps ≤ D.s) (ht : (((ps.map PlaneOpt.cost).sum : ℕ) : WithTop ℕ) < t) :
    ∀ q ≤ ps.length, ∃ c' : ℕ, (D.layersBelow t D.balOpts q)[D.packKey
      (List.ofFn (BalData.sumδ (ps.take q))) (BalData.sumJ (ps.take q))]? = some c' ∧
      c' ≤ ((ps.take q).map PlaneOpt.cost).sum
  | 0, _ => by
    refine ⟨0, ?_, Nat.zero_le _⟩
    have h0 : List.ofFn (BalData.sumδ (ps.take 0)) = zeroVec n := by
      simp only [List.take_zero, zeroVec]
      rfl
    have hj0 : BalData.sumJ (ps.take 0) = 0 := by simp [BalData.sumJ]
    rw [h0, hj0]
    simp [BalData.layersBelow]
  | q + 1, hq => by
    obtain ⟨c', hc', hle⟩ := D.layersBelow_dominate t ps hps hnorm hj ht q (by omega)
    set x := ps[q]'(by omega) with hx
    have htake : ps.take (q + 1) = ps.take q ++ [x] := List.take_succ_eq_append_getElem (by omega)
    obtain ⟨hopt, hr, hG, hcost⟩ := hps x (List.getElem_mem _)
    obtain ⟨g, hg⟩ := WithTop.ne_top_iff_exists.mp hG
    rw [← hg] at hcost
    have hcost' : D.optCost (List.ofFn x.δ) + g ≤ x.cost := by
      have h : ((D.optCost (List.ofFn x.δ) + g : ℕ) : WithTop ℕ) ≤ (x.cost : WithTop ℕ) := hcost
      exact WithTop.coe_le_coe.mp h
    have hJle : ∀ q', BalData.sumJ (ps.take q') ≤ D.s := fun q' => by
      refine le_trans ?_ hj
      simp only [BalData.sumJ, List.map_take]
      exact sum_take_le _ _
    -- The candidate's cost is at most the prefix's, hence below `t`.
    have hcand : c' + D.optCost (List.ofFn x.δ) + g ≤ ((ps.take (q + 1)).map PlaneOpt.cost).sum := by
      rw [htake, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero]
      omega
    have hprefix : ((ps.take (q + 1)).map PlaneOpt.cost).sum ≤ (ps.map PlaneOpt.cost).sum := by
      rw [List.map_take]
      exact sum_take_le _ _
    have hlt : ((c' + D.optCost (List.ofFn x.δ) + g : ℕ) : WithTop ℕ) < t :=
      lt_of_le_of_lt (WithTop.coe_le_coe.mpr (hcand.trans hprefix)) ht
    have hpre : ((c' + D.optCost (List.ofFn x.δ) : ℕ) : WithTop ℕ) < t :=
      lt_of_le_of_lt (WithTop.coe_le_coe.mpr (Nat.le_add_right _ _)) hlt
    -- The prefix state decodes, and plane `x` extends it.
    have hdec := D.unpack_packKey (v := List.ofFn (BalData.sumδ (ps.take q)))
      (j := BalData.sumJ (ps.take q)) (by simp) (hnorm q (by omega)) (hJle q)
    have hv : List.zipWith (· + ·) (List.ofFn (BalData.sumδ (ps.take q))) (List.ofFn x.δ) =
        List.ofFn (BalData.sumδ (ps.take (q + 1))) := by
      rw [zipWith_add_ofFn]
      congr 1
      funext i
      simp [htake, BalData.sumδ]
    have hj' : BalData.sumJ (ps.take q) + optSize (n := n) (List.ofFn x.δ) + x.r =
        BalData.sumJ (ps.take (q + 1)) := by
      simp only [BalData.sumJ, htake, List.map_append, List.sum_append, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil]
      omega
    have hcr : (x.r, g) ∈ D.crossings (D.optLoad (List.ofFn x.δ)) := by
      unfold BalData.crossings
      refine List.mem_filterMap.mpr ⟨x.r, hr, ?_⟩
      rw [← hg]
    -- The candidate built from the prefix state and plane `x` survives the pruning.
    have hmem : (D.packKey (List.ofFn (BalData.sumδ (ps.take (q + 1))))
        (BalData.sumJ (ps.take (q + 1))), c' + D.optCost (List.ofFn x.δ) + g) ∈
          D.candidatesBelow t D.balOpts (D.layersBelow t D.balOpts q) := by
      unfold BalData.candidatesBelow
      refine List.mem_flatMap.mpr ⟨(D.packKey (List.ofFn (BalData.sumδ (ps.take q)))
        (BalData.sumJ (ps.take q)), c'), Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hc', ?_⟩
      refine List.mem_flatMap.mpr ⟨⟨List.ofFn x.δ, D.optCost (List.ofFn x.δ),
        optSize (n := n) (List.ofFn x.δ), D.crossings (D.optLoad (List.ofFn x.δ))⟩,
        List.mem_map.mpr ⟨_, hopt, rfl⟩, ?_⟩
      simp only [hdec.1, hdec.2, (ltTop_iff _ _).mpr hpre, ite_true, normAdd_eq, packAdd_eq, hv,
        ite_eq_left (hnorm (q + 1) hq)]
      refine List.mem_filterMap.mpr ⟨(x.r, g), hcr, ?_⟩
      dsimp only
      rw [hj', ite_eq_left ⟨hJle (q + 1), (ltTop_iff _ _).mpr hlt⟩, BalData.packKey]
    obtain ⟨hdom, -⟩ := foldl_insertMin (D.candidatesBelow t D.balOpts (D.layersBelow t D.balOpts q)) ∅
    obtain ⟨c₃, h₃, hle₃⟩ := hdom _ hmem
    refine ⟨c₃, ?_, hle₃.trans hcand⟩
    show (D.stepBelow t D.balOpts (D.layersBelow t D.balOpts q))[_]? = _
    rw [D.stepBelow_eq]
    exact h₃

section Planes

variable (cfg : RoleConfig n p)

/-- Drop-offs and pick-ups of plane `k` at the same city. -/
def RoleConfig.shared (k : Fin p) : Multiset (Fin n) := cfg.drop k ∩ cfg.pick k
/-- Drop-offs of plane `k` left after cancelling. -/
def RoleConfig.dplus (k : Fin p) : Multiset (Fin n) := cfg.drop k - cfg.pick k
/-- Pick-ups of plane `k` left after cancelling. -/
def RoleConfig.dminus (k : Fin p) : Multiset (Fin n) := cfg.pick k - cfg.drop k

theorem RoleConfig.drop_eq (k : Fin p) : cfg.drop k = cfg.shared k + cfg.dplus k := by
  ext i
  simp only [RoleConfig.shared, RoleConfig.dplus, Multiset.count_add, Multiset.count_inter,
    Multiset.count_sub]
  omega

theorem RoleConfig.pick_eq (k : Fin p) : cfg.pick k = cfg.shared k + cfg.dminus k := by
  ext i
  simp only [RoleConfig.shared, RoleConfig.dminus, Multiset.count_add, Multiset.count_inter,
    Multiset.count_sub]
  omega

theorem RoleConfig.count_dplus_or (k : Fin p) (i : Fin n) :
    (cfg.dplus k).count i = 0 ∨ (cfg.dminus k).count i = 0 := by
  simp only [RoleConfig.dplus, RoleConfig.dminus, Multiset.count_sub]
  omega

/-- The imbalance of plane `k`. -/
def RoleConfig.delta (k : Fin p) (i : Fin n) : ℤ :=
  ((cfg.dplus k).count i : ℤ) - (cfg.dminus k).count i

theorem RoleConfig.sum_dplus_eq : ∑ k, cfg.dplus k = ∑ k, cfg.dminus k := by
  have h := cfg.sum_drop_eq_sum_pick
  simp only [cfg.drop_eq, cfg.pick_eq, Finset.sum_add_distrib] at h
  exact add_left_cancel h

/-- The number of links after cancelling. -/
def RoleConfig.links : ℕ := ∑ k, (cfg.dplus k).card

theorem RoleConfig.card_groups_eq (k : Fin p) : (cfg.groups k).card =
    2 * (cfg.shared k).card + (cfg.dplus k).card + (cfg.dminus k).card + (cfg.cross k).card := by
  rw [RoleConfig.card_groups, cfg.drop_eq, cfg.pick_eq]
  simp only [Multiset.card_add]
  omega

theorem RoleConfig.two_links_add_le : 2 * cfg.links + p ≤ size cfg.groups := by
  have hc : ∑ k, (cfg.dminus k).card = ∑ k, (cfg.dplus k).card := by
    rw [← Multiset.card_sum, ← Multiset.card_sum, cfg.sum_dplus_eq]
  have h₁ : ∀ k, (cfg.dplus k).card + (cfg.dminus k).card + 1 ≤ (cfg.groups k).card := by
    intro k
    rw [cfg.card_groups_eq]
    obtain ⟨r, hr⟩ := cfg.odd_card_cross k
    omega
  have := Finset.sum_le_sum fun k (_ : k ∈ (univ : Finset (Fin p))) => h₁ k
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one, hc] at this
  unfold RoleConfig.links
  rw [size]
  omega

theorem RoleConfig.natAbs_delta (k : Fin p) (i : Fin n) :
    (cfg.delta k i).natAbs = (cfg.dplus k).count i + (cfg.dminus k).count i := by
  unfold RoleConfig.delta
  rcases cfg.count_dplus_or k i with h | h <;> rw [h] <;> omega

/-- **Every plane's imbalance has norm at most the number of links.** -/
theorem RoleConfig.norm_delta_le (k : Fin p) :
    ∑ i, (cfg.delta k i).natAbs ≤ cfg.links := by
  have hbal : ∀ i, ∑ k', (cfg.dplus k').count i = ∑ k', (cfg.dminus k').count i := fun i => by
    rw [← Multiset.count_sum', ← Multiset.count_sum', cfg.sum_dplus_eq]
  have hlinks : cfg.links = ∑ i, ∑ k', (cfg.dplus k').count i := by
    unfold RoleConfig.links
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k' _ => card_eq_sum_count _
  rw [hlinks]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [cfg.natAbs_delta]
  rcases cfg.count_dplus_or k i with h | h
  · rw [h, zero_add, hbal i]
    exact Finset.single_le_sum (f := fun k' => (cfg.dminus k').count i) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ k)
  · rw [h, add_zero]
    exact Finset.single_le_sum (f := fun k' => (cfg.dplus k').count i) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ k)

/-- The plane options of a configuration. -/
def RoleConfig.planeOpts (c : Fin n → ℕ) : List (PlaneOpt n) :=
  List.ofFn fun k => ⟨cfg.delta k, (cfg.cross k + cfg.shared k + cfg.shared k).card,
    cost c (cfg.groups k)⟩

/-- **Every prefix of planes has imbalance norm at most the number of links.** -/
theorem RoleConfig.norm_prefix_le (c : Fin n → ℕ) (q : ℕ) :
    vecNorm (List.ofFn (BalData.sumδ ((cfg.planeOpts c).take q))) ≤ cfg.links := by
  have hbal : ∀ i, ∑ k', (cfg.dplus k').count i = ∑ k', (cfg.dminus k').count i := fun i => by
    rw [← Multiset.count_sum', ← Multiset.count_sum', cfg.sum_dplus_eq]
  have hlinks : cfg.links = ∑ i, ∑ k', (cfg.dplus k').count i := by
    unfold RoleConfig.links
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k' _ => card_eq_sum_count _
  rw [vecNorm_ofFn, hlinks]
  refine Finset.sum_le_sum fun i _ => ?_
  have key : BalData.sumδ ((cfg.planeOpts c).take q) i =
      (((List.ofFn fun k => ((cfg.dplus k).count i, (cfg.dminus k).count i)).take q).map
        fun x => (x.1 : ℤ) - x.2).sum := by
    simp only [BalData.sumδ, RoleConfig.planeOpts, List.map_take, List.map_ofFn]
    rfl
  rw [key]
  set P := (List.ofFn fun k => ((cfg.dplus k).count i, (cfg.dminus k).count i)).take q
  have hsub : (P.map fun x => (x.1 : ℤ) - x.2).sum =
      ((P.map Prod.fst).sum : ℤ) - ((P.map Prod.snd).sum : ℤ) := sum_map_sub_eq P
  have hA : (P.map Prod.fst).sum ≤ ∑ k', (cfg.dplus k').count i := by
    simp only [P, List.map_take, List.map_ofFn]
    refine (sum_take_le _ q).trans (le_of_eq ?_)
    rw [List.sum_ofFn]
    rfl
  have hB : (P.map Prod.snd).sum ≤ ∑ k', (cfg.dminus k').count i := by
    simp only [P, List.map_take, List.map_ofFn]
    refine (sum_take_le _ q).trans (le_of_eq ?_)
    rw [List.sum_ofFn]
    rfl
  rw [hsub]
  have := hbal i
  omega

theorem RoleConfig.sumδ_planeOpts (c : Fin n → ℕ) :
    BalData.sumδ (cfg.planeOpts c) = fun _ => 0 := by
  funext i
  simp only [BalData.sumδ, RoleConfig.planeOpts, List.map_ofFn, List.sum_ofFn,
    Function.comp_def, RoleConfig.delta, Finset.sum_sub_distrib]
  rw [← Nat.cast_sum, ← Nat.cast_sum, ← Multiset.count_sum', ← Multiset.count_sum',
    cfg.sum_dplus_eq, sub_self]

end Planes

/-! ### The bound -/

/-- The planes of a configuration, as the program sees them: each an option, every prefix of
norm at most `links`, `s` landings in all. -/
theorem BalData.planeOpts_facts (D : BalData n) (dR dbR : Fin n → ℕ)
    (dc : Fin n → Fin n → ℕ) (hdW : D.dW = fun i => 2 * dR i)
    (hpW : D.pW = fun i => 2 * dbR i) (hlinks : D.s ≤ 2 * D.links + p)
    (hG : ∀ r τ (Y : Multiset (Fin n)), Y.card = r → r ≤ D.s → τ ≤ D.T →
      load (fillW dR dbR) Y ≤ τ → D.G r τ ≤ cost D.c Y)
    (cfg : RoleConfig n p) (hsize : size cfg.groups = D.s)
    (hload : ∀ k, cfg.roleLoad ⟨dR, dbR, dc⟩ k ≤ D.T) :
    (∀ x ∈ cfg.planeOpts D.c, D.PlaneOK x) ∧
      (∀ q ≤ (cfg.planeOpts D.c).length,
        vecNorm (List.ofFn (BalData.sumδ ((cfg.planeOpts D.c).take q))) ≤ D.links) ∧
      BalData.sumJ (cfg.planeOpts D.c) = D.s := by
  set ps := cfg.planeOpts D.c with hps
  have hN := cfg.two_links_add_le
  have hcardk : ∀ k, (cfg.groups k).card ≤ size cfg.groups := fun k =>
    Finset.single_le_sum (f := fun j => (cfg.groups j).card) (fun j _ => Nat.zero_le _)
      (Finset.mem_univ k)
  -- Every plane is an option of the program.
  have hok : ∀ x ∈ ps, D.PlaneOK x := by
    intro x hx
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hx
    have hnat := cfg.natAbs_delta k
    have hcoord : ∀ i, coord (List.ofFn (cfg.delta k)) i = cfg.delta k i := coord_ofFn _
    have hsize' : optSize (n := n) (List.ofFn (cfg.delta k)) =
        (cfg.dplus k).card + (cfg.dminus k).card := by
      simp only [optSize, hcoord, hnat, Finset.sum_add_distrib, ← card_eq_sum_count]
    have hloadδ : D.optLoad (List.ofFn (cfg.delta k)) =
        load D.dW (cfg.dplus k) + load D.pW (cfg.dminus k) := by
      simp only [BalData.optLoad, hcoord, load_eq_sum_count, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold RoleConfig.delta
      rcases cfg.count_dplus_or k i with h | h <;> rw [h] <;> split_ifs <;> simp_all
      omega
    have hcostδ : D.optCost (List.ofFn (cfg.delta k)) =
        cost D.c (cfg.dplus k) + cost D.c (cfg.dminus k) := by
      simp only [BalData.optCost, hcoord, hnat, mul_add, Finset.sum_add_distrib]
      show _ = load D.c _ + load D.c _
      rw [load_eq_sum_count, load_eq_sum_count]
    have hrl := hload k
    unfold RoleConfig.roleLoad at hrl
    simp only at hrl
    rw [cfg.drop_eq, cfg.pick_eq, load_add, load_add] at hrl
    have hfill : load (fillW dR dbR) (cfg.cross k + cfg.shared k + cfg.shared k) =
        load dR (cfg.cross k) + load dbR (cfg.cross k) + 2 * load dR (cfg.shared k) +
          2 * load dbR (cfg.shared k) := by
      rw [load_add, load_add]
      have e₁ : load (fillW dR dbR) (cfg.cross k) = load dR (cfg.cross k) + load dbR (cfg.cross k) :=
        load_add_fun _ _ _
      have e₂ : load (fillW dR dbR) (cfg.shared k) =
          load dR (cfg.shared k) + load dbR (cfg.shared k) := load_add_fun _ _ _
      omega
    have hdWl : load D.dW (cfg.dplus k) = 2 * load dR (cfg.dplus k) := by
      rw [hdW]; simp only [load]; rw [Multiset.sum_map_mul_left]
    have hpWl : load D.pW (cfg.dminus k) = 2 * load dbR (cfg.dminus k) := by
      rw [hpW]; simp only [load]; rw [Multiset.sum_map_mul_left]
    have hlnorm : (cfg.dplus k).card + (cfg.dminus k).card ≤ D.links := by
      have := cfg.norm_delta_le k
      simp only [hnat, Finset.sum_add_distrib, ← card_eq_sum_count] at this
      omega
    have hr_le : (cfg.cross k + cfg.shared k + cfg.shared k).card ≤ D.s := by
      have := cfg.card_groups_eq k
      have := hcardk k
      simp only [Multiset.card_add]
      omega
    have hGle := hG _ (D.T - D.optLoad (List.ofFn (cfg.delta k)))
      (cfg.cross k + cfg.shared k + cfg.shared k) rfl hr_le (Nat.sub_le _ _) (by omega)
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine List.mem_filter.mpr ⟨mem_enumVecs n D.links _ (by simp) ?_, ?_⟩
      · rw [vecNorm_ofFn]
        simp only [hnat, Finset.sum_add_distrib, ← card_eq_sum_count]
        exact hlnorm
      · simp only [decide_eq_true_eq]
        omega
    · simp only [BalData.oddUpTo, List.mem_map, List.mem_range]
      obtain ⟨r, hr⟩ := cfg.odd_card_cross k
      refine ⟨r + (cfg.shared k).card, ?_, ?_⟩
      · simp only [Multiset.card_add] at hr_le
        omega
      · simp only [Multiset.card_add]
        omega
    · exact ne_top_of_le_ne_top (WithTop.coe_ne_top) hGle
    · refine (add_le_add le_rfl hGle).trans (le_of_eq ?_)
      rw [hcostδ]
      have e : cost D.c (cfg.dplus k) + cost D.c (cfg.dminus k) +
          cost D.c (cfg.cross k + cfg.shared k + cfg.shared k) = cost D.c (cfg.groups k) := by
        simp only [RoleConfig.groups, cfg.drop_eq, cfg.pick_eq, cost_add]
        omega
      exact_mod_cast e
  -- The prefixes.
  have hlen : ps.length = p := by simp [hps, RoleConfig.planeOpts]
  have hnorm : ∀ q ≤ ps.length, vecNorm (List.ofFn (BalData.sumδ (ps.take q))) ≤ D.links :=
    fun q _ => (cfg.norm_prefix_le D.c q).trans (by omega)
  have hJ : BalData.sumJ ps = D.s := by
    rw [← hsize, size]
    simp only [BalData.sumJ, hps, RoleConfig.planeOpts, List.map_ofFn, List.sum_ofFn,
      Function.comp_def]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hnat := cfg.natAbs_delta k
    have hcoord : ∀ i, coord (List.ofFn (cfg.delta k)) i = cfg.delta k i := coord_ofFn _
    rw [cfg.card_groups_eq]
    simp only [optSize, hcoord, hnat, Finset.sum_add_distrib, ← card_eq_sum_count,
      Multiset.card_add]
    omega
  exact ⟨hok, hnorm, hJ⟩

/-- **The `balanced` program is a lower bound** on the cost of every balanced role configuration
with `s` landings and role loads at most `T`, for durations `dR`, `dbR` (scaled) when the program
weighs a drop-off `2 dR`, a pick-up `2 dbR`, `links ≥ (s − p)/2`, and `G` bounds the crossings. -/
theorem BalData.value_le_totalCost (D : BalData n) (dR dbR : Fin n → ℕ)
    (dc : Fin n → Fin n → ℕ) (hdW : D.dW = fun i => 2 * dR i)
    (hpW : D.pW = fun i => 2 * dbR i) (hlinks : D.s ≤ 2 * D.links + p)
    (hG : ∀ r τ (Y : Multiset (Fin n)), Y.card = r → r ≤ D.s → τ ≤ D.T →
      load (fillW dR dbR) Y ≤ τ → D.G r τ ≤ cost D.c Y)
    (cfg : RoleConfig n p) (hsize : size cfg.groups = D.s)
    (hload : ∀ k, cfg.roleLoad ⟨dR, dbR, dc⟩ k ≤ D.T) :
    D.value p ≤ (totalCost D.c cfg.groups : WithTop ℕ) := by
  obtain ⟨hok, hnorm, hJ⟩ := D.planeOpts_facts dR dbR dc hdW hpW hlinks hG cfg hsize hload
  set ps := cfg.planeOpts D.c with hps
  have hlen : ps.length = p := by simp [hps, RoleConfig.planeOpts]
  obtain ⟨c', hc', hle⟩ := D.layers_dominate ps hok hnorm hJ.le p (by omega)
  have htk : ps.take p = ps := by rw [← hlen, List.take_length]
  rw [htk] at hc' hle
  rw [hJ, cfg.sumδ_planeOpts] at hc'
  have hz : (List.ofFn fun _ : Fin n => (0 : ℤ)) = zeroVec n := rfl
  rw [hz] at hc'
  unfold BalData.value
  rw [hc', Option.getD_some]
  refine hle.trans (le_of_eq ?_)
  simp only [hps, RoleConfig.planeOpts, List.map_ofFn, List.sum_ofFn, Function.comp_def,
    totalCost]


/-- **The `balanced` program pruned at `t` is a lower bound** on the cost of every balanced role
configuration cheaper than `t`, under the hypotheses of `BalData.value_le_totalCost`. -/
theorem foldl_min_le_init {α : Type} (f : α → WithTop ℕ) :
    ∀ (L : List α) (b : WithTop ℕ), L.foldl (fun b y => min b (f y)) b ≤ b
  | [], _ => le_rfl
  | y :: L, b => (foldl_min_le_init f L (min b (f y))).trans (min_le_left _ _)

theorem foldl_min_le_mem {α : Type} (f : α → WithTop ℕ) :
    ∀ (L : List α) (b : WithTop ℕ) {x : α}, x ∈ L → L.foldl (fun b y => min b (f y)) b ≤ f x
  | y :: L, b, x, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact (foldl_min_le_init f L _).trans (min_le_right _ _)
    · exact foldl_min_le_mem f L _ h

/-- **The pruned program with its last plane by lookup is a lower bound** on every list of planes
that are options, keep every prefix within the norm bound, land `s` times and balance, and cost
less than `t`. -/
theorem BalData.valueBelow_le_planes (D : BalData n) (t : WithTop ℕ) (ps : List (PlaneOpt n))
    (hps : ∀ x ∈ ps, D.PlaneOK x)
    (hnorm : ∀ q ≤ ps.length, vecNorm (List.ofFn (BalData.sumδ (ps.take q))) ≤ D.links)
    (hJ : BalData.sumJ ps = D.s) (hzero : BalData.sumδ ps = fun _ => 0)
    (ht : (((ps.map PlaneOpt.cost).sum : ℕ) : WithTop ℕ) < t) :
    ∀ p, ps.length = p → D.valueBelow t p ≤ (((ps.map PlaneOpt.cost).sum : ℕ) : WithTop ℕ)
  | 0, hlen => by
    have hnil : ps = [] := List.eq_nil_of_length_eq_zero hlen
    have hs : D.s = 0 := by rw [← hJ, hnil]; simp [BalData.sumJ]
    simp [BalData.valueBelow, BalData.layersBelow, hs]
  | p + 1, hlen => by
    obtain ⟨c', hc', hle⟩ := D.layersBelow_dominate t ps hps hnorm hJ.le ht p (by omega)
    set x := ps[p]'(by omega) with hx
    have htake : ps.take (p + 1) = ps.take p ++ [x] := List.take_succ_eq_append_getElem (by omega)
    have htk : ps.take (p + 1) = ps := by rw [← hlen, List.take_length]
    have hsplit : ps = ps.take p ++ [x] := htk.symm.trans htake
    obtain ⟨hopt, hr, hG, hcost⟩ := hps x (List.getElem_mem _)
    obtain ⟨g, hg⟩ := WithTop.ne_top_iff_exists.mp hG
    rw [← hg] at hcost
    have hcost' : D.optCost (List.ofFn x.δ) + g ≤ x.cost := by
      have h : ((D.optCost (List.ofFn x.δ) + g : ℕ) : WithTop ℕ) ≤ (x.cost : WithTop ℕ) := hcost
      exact WithTop.coe_le_coe.mp h
    have hJp : BalData.sumJ (ps.take p) + optSize (n := n) (List.ofFn x.δ) + x.r = D.s := by
      rw [← hJ]
      conv_rhs => rw [hsplit]
      simp only [BalData.sumJ, List.map_append, List.sum_append, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil]
      omega
    have hdec := D.unpack_packKey (v := List.ofFn (BalData.sumδ (ps.take p)))
      (j := BalData.sumJ (ps.take p)) (by simp) (hnorm p (by omega)) (by omega)
    -- The last plane's imbalance is minus the prefix's.
    have hδ : (List.ofFn (BalData.sumδ (ps.take p))).map (- ·) = List.ofFn x.δ := by
      rw [List.map_ofFn]
      congr 1
      funext i
      have h0 := congrFun hzero i
      conv_lhs at h0 => rw [hsplit]
      simp only [BalData.sumδ, List.map_append, List.sum_append, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero] at h0
      simp only [Function.comp_apply, BalData.sumδ]
      omega
    have hload : D.optLoad (List.ofFn x.δ) ≤ D.T := by
      have := (List.mem_filter.mp hopt).2
      simpa using this
    have hodd : x.r % 2 = 1 := by
      obtain ⟨k, -, hk⟩ := List.mem_map.mp hr
      omega
    have hlast : D.lastMove (D.packKey (List.ofFn (BalData.sumδ (ps.take p)))
        (BalData.sumJ (ps.take p))) c' = ((c' + D.optCost (List.ofFn x.δ) + g : ℕ) : WithTop ℕ) := by
      unfold BalData.lastMove
      simp only [hdec.1, hdec.2, hδ]
      have hr' : D.s - BalData.sumJ (ps.take p) - optSize (n := n) (List.ofFn x.δ) = x.r := by
        omega
      rw [hr', ite_eq_left ⟨by omega, hload, hodd⟩, ← hg]
    have htot : (ps.map PlaneOpt.cost).sum = ((ps.take p).map PlaneOpt.cost).sum + x.cost := by
      conv_lhs => rw [hsplit]
      simp
    simp only [BalData.valueBelow, Std.HashMap.fold_eq_foldl_toList]
    refine (foldl_min_le_mem (fun y : ℕ × ℕ => D.lastMove y.1 y.2) _ ⊤
      (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hc')).trans ?_
    show D.lastMove _ c' ≤ _
    rw [hlast]
    have hfin : c' + D.optCost (List.ofFn x.δ) + g ≤ (ps.map PlaneOpt.cost).sum := by
      rw [htot]
      omega
    exact WithTop.coe_le_coe.mpr hfin

/-- **The `balanced` program pruned at `t` is a lower bound** on the cost of every balanced role
configuration cheaper than `t`, under the hypotheses of `BalData.value_le_totalCost`. -/
theorem BalData.valueBelow_le_totalCost (D : BalData n) (dR dbR : Fin n → ℕ)
    (dc : Fin n → Fin n → ℕ) (hdW : D.dW = fun i => 2 * dR i)
    (hpW : D.pW = fun i => 2 * dbR i) (hlinks : D.s ≤ 2 * D.links + p)
    (hG : ∀ r τ (Y : Multiset (Fin n)), Y.card = r → r ≤ D.s → τ ≤ D.T →
      load (fillW dR dbR) Y ≤ τ → D.G r τ ≤ cost D.c Y)
    (cfg : RoleConfig n p) (hsize : size cfg.groups = D.s)
    (hload : ∀ k, cfg.roleLoad ⟨dR, dbR, dc⟩ k ≤ D.T) (t : WithTop ℕ)
    (ht : (totalCost D.c cfg.groups : WithTop ℕ) < t) :
    D.valueBelow t p ≤ (totalCost D.c cfg.groups : WithTop ℕ) := by
  obtain ⟨hok, hnorm, hJ⟩ := D.planeOpts_facts dR dbR dc hdW hpW hlinks hG cfg hsize hload
  have hlen : (cfg.planeOpts D.c).length = p := by simp [RoleConfig.planeOpts]
  have htot : ((cfg.planeOpts D.c).map PlaneOpt.cost).sum = totalCost D.c cfg.groups := by
    simp only [RoleConfig.planeOpts, List.map_ofFn, List.sum_ofFn, Function.comp_def, totalCost]
  have h := D.valueBelow_le_planes t (cfg.planeOpts D.c) hok hnorm hJ (cfg.sumδ_planeOpts D.c)
    (by rw [htot]; exact ht) p hlen
  rwa [htot] at h

end ZenoFront
