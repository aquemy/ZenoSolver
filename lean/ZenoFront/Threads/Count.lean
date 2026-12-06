/-
Copyright (c) 2026 Hother. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ZenoFront.Threads.GraphFinite
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Group.List
public import Mathlib.Data.List.Permutation
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic

/-!
# The number of thread configurations

How long the lists of `Threads/Finite.lean` and `Threads/GraphFinite.lean` are. For `n` cities,
`p` planes and `r` routes the list of the thread configurations has, for every list of `r`
return routes with `F` flights in all, `F!` orders of the flights, the cuts of an order into `p`
consecutive blocks, and `n` cities for each of the `F + p` ways. There are
`ρ_n = ∑_{k=1}^{n} n!/(n-k)!` return routes, a route has at most `n + 1` flights, and a list of
`F` flights is cut into `p + 1` blocks in `C(F + p, p)` ways. This gives the exact length of the
list as a sum over the lists of routes, and the bound of Corollary 3.3 of
`doc/theory/thread-configurations.md` in an explicit form.

On a flight graph the routes are the return routes of the graph and a way is one of the simple
paths between two locations, so the same count holds with the number `σ` of return routes in
place of `ρ_n` and the largest number `ω` of simple paths between two locations in place of `n`.
A return route is a simple path from `C_G` to `C_I`, so `σ ≤ ω`.

## Main definitions

* `ZenoFront.numSplits`: the number of ways to cut a list into consecutive pieces.
* `ZenoFront.configCount`: `F! · numSplits p F · w ^ (F + p)`.
* `ZenoFront.ThreadConfig.numRoutes`: `ρ_n`.
* `ZenoFront.ThreadConfig.numConfigs`: the length of the list, computed without the list.
* `ZenoFront.GThreadConfig.maxWays`: the largest number of simple paths of a flight graph
  between two locations.

## Main results

* `ZenoFront.length_splits`, `ZenoFront.length_nodupLists`,
  `ZenoFront.ThreadConfig.length_routeLists`: the cuts, the lists without repetition, the
  routes.
* `ZenoFront.ThreadConfig.length_enum`: the list has `numConfigs n p r` configurations.
* `ZenoFront.ThreadConfig.length_enum_le`: it has at most
  `ρ_n ^ r · F! · C(F + p, p) · n ^ (F + p + 1)` configurations for `p + 1` planes, with
  `F = r (n + 1)`.
* `ZenoFront.GThreadConfig.isWay_of_mem_routeLists`,
  `ZenoFront.GThreadConfig.length_routeLists_le_wayLists`: a return route of a flight graph is a
  simple path from `C_G` to `C_I`.
* `ZenoFront.GThreadConfig.length_enum_le`, `ZenoFront.GThreadConfig.length_enum_le_maxWays`:
  the list on a flight graph has at most `σ ^ r · F! · C(F + p, p) · ω ^ (F + p + 1)`
  configurations for `p + 1` planes, and `σ ≤ ω`.
* `ZenoFront.length_threadFront_le`, `ZenoFront.length_gThreadFront_le`: the computed fronts
  have at most as many points as the lists have configurations.
-/

@[expose] public section

namespace ZenoFront

section Lists
variable {α : Type*}

theorem length_listsOfLength (S : List α) : ∀ m : ℕ, (listsOfLength S m).length = S.length ^ m
  | 0 => rfl
  | m + 1 => by
    simp only [listsOfLength, List.length_flatMap, List.length_map, length_listsOfLength S m,
      List.map_const', List.sum_replicate, smul_eq_mul, pow_succ, Nat.mul_comm]

theorem length_prodLists : ∀ Ss : List (List α),
    (prodLists Ss).length = (Ss.map List.length).prod
  | [] => rfl
  | S :: Ss => by
    simp only [prodLists, List.length_flatMap, List.length_map, length_prodLists Ss,
      List.map_const', List.sum_replicate, smul_eq_mul, List.map_cons, List.prod_cons]

/-- The number of ways to cut a list of length `L` into `p` consecutive pieces. -/
def numSplits : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | p + 1, L => (L + p).choose p

theorem sum_range_numSplits_zero : ∀ L : ℕ,
    ((List.range (L + 1)).map fun i => numSplits 0 (L - i)).sum = 1
  | 0 => rfl
  | L + 1 => by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.sum_cons]
    have := sum_range_numSplits_zero L
    simpa [Function.comp_def, numSplits] using this

theorem sum_range_choose (q : ℕ) : ∀ L : ℕ,
    ((List.range (L + 1)).map fun i => (L - i + q).choose q).sum = (L + q + 1).choose (q + 1)
  | 0 => by simp
  | L + 1 => by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.sum_cons]
    have := sum_range_choose q L
    simp only [Function.comp_def, Nat.succ_eq_add_one, Nat.add_sub_add_right, Nat.sub_zero]
      at this ⊢
    rw [this, show L + 1 + q + 1 = (L + q + 1) + 1 by omega, Nat.choose_succ_succ (L + q + 1) q,
      show L + 1 + q = L + q + 1 by omega]

theorem length_splits : ∀ (p : ℕ) (l : List α), (splits p l).length = numSplits p l.length
  | 0, [] => rfl
  | 0, _ :: _ => rfl
  | p + 1, l => by
    have h : ∀ i, (splits p (l.drop i)).length = numSplits p (l.length - i) := fun i => by
      rw [length_splits p, List.length_drop]
    simp only [splits, List.length_flatMap, List.length_map, h]
    cases p with
    | zero => simpa [numSplits] using sum_range_numSplits_zero l.length
    | succ q => simpa [numSplits, Nat.add_assoc] using sum_range_choose q l.length

theorem numSplits_succ_mono (p : ℕ) {L L' : ℕ} (h : L ≤ L') :
    numSplits (p + 1) L ≤ numSplits (p + 1) L' :=
  Nat.choose_le_choose p (by omega)

theorem flatMap_filter_of_forall {β : Type*} (P : α → Bool) (F G : α → List β) :
    ∀ l : List α, (∀ x ∈ l, F x = if P x then G x else []) →
      l.flatMap F = (l.filter P).flatMap G
  | [], _ => rfl
  | x :: l, h => by
    have ih := flatMap_filter_of_forall P F G l fun y hy => h y (List.mem_cons_of_mem _ hy)
    have hx := h x List.mem_cons_self
    by_cases hP : P x
    · simp [hP, hx, ih]
    · simp [hP, hx, ih]

theorem filter_notMem_nodupLists [DecidableEq α] (S : List α) (a : α) : ∀ m : ℕ,
    (nodupLists S m).filter (fun l => a ∉ l) = nodupLists (S.filter (· ≠ a)) m
  | 0 => by simp [nodupLists]
  | m + 1 => by
    have ih := filter_notMem_nodupLists S a m
    simp only [nodupLists, List.filter_cons, List.not_mem_nil, not_false_eq_true, decide_true,
      ↓reduceIte, List.filter_flatMap, List.cons.injEq, true_and]
    refine flatMap_filter_of_forall _ _ _ S fun b _ => ?_
    by_cases hb : b = a
    · subst hb
      simp [List.filter_map, Function.comp_def]
    · have hb' : a ≠ b := fun h => hb h.symm
      simp only [ne_eq, hb, not_false_eq_true, decide_true, ↓reduceIte, List.filter_map]
      congr 1
      rw [← ih, List.filter_filter, List.filter_filter]
      congr 1
      funext l
      simp only [Function.comp_def, List.mem_cons, hb', false_or]
      exact Bool.and_comm _ _

/-- The number of lists without repetition of at most `m` elements among `s`. -/
def numNodup (s m : ℕ) : ℕ := ∑ k ∈ Finset.range (m + 1), s.descFactorial k

theorem numNodup_zero (s : ℕ) : numNodup s 0 = 1 := by simp [numNodup]

theorem numNodup_succ (s m : ℕ) : numNodup s (m + 1) = 1 + s * numNodup (s - 1) m := by
  rw [numNodup, Finset.sum_range_succ', numNodup, Finset.mul_sum, Nat.descFactorial_zero, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  cases s with
  | zero => simp
  | succ t => rw [Nat.succ_descFactorial_succ, Nat.add_sub_cancel]

theorem length_nodupLists [DecidableEq α] : ∀ (m : ℕ) {S : List α}, S.Nodup →
    (nodupLists S m).length = numNodup S.length m
  | 0, _, _ => by simp [nodupLists, numNodup_zero]
  | m + 1, S, hS => by
    have h : ∀ b ∈ S, ((nodupLists S m).filter fun l => b ∉ l).length =
        numNodup (S.length - 1) m := fun b hb => by
      have he : S.filter (· ≠ b) = S.erase b := by
        rw [hS.erase_eq_filter]
        exact List.filter_congr fun x _ => by by_cases h : x = b <;> simp [h]
      rw [filter_notMem_nodupLists, length_nodupLists m (hS.filter _), he,
        List.length_erase_of_mem hb]
    rw [numNodup_succ]
    simp only [nodupLists, List.length_cons, List.length_flatMap, List.length_map]
    rw [List.map_congr_left h, List.map_const', List.sum_replicate, smul_eq_mul, add_comm]


theorem nodupLists_eq_nil_cons [DecidableEq α] (S : List α) : ∀ m : ℕ,
    ∃ rest, nodupLists S m = [] :: rest ∧ ∀ l ∈ rest, l ≠ []
  | 0 => ⟨[], rfl, by simp⟩
  | m + 1 => ⟨_, rfl, fun l hl => by
      simp only [List.mem_flatMap, List.mem_map] at hl
      obtain ⟨a, -, l', -, rfl⟩ := hl
      simp⟩

theorem sum_map_le_length_mul {β : Type*} (l : List β) (f : β → ℕ) (c : ℕ)
    (h : ∀ x ∈ l, f x ≤ c) : (l.map f).sum ≤ l.length * c := by
  have := List.sum_le_length_nsmul (l.map f) c (by simpa using h)
  simpa using this

/-- The listed lists without repetition are listed once. -/
theorem nodup_nodupLists [DecidableEq α] {S : List α} (hS : S.Nodup) :
    ∀ m : ℕ, (nodupLists S m).Nodup
  | 0 => by simp [nodupLists]
  | m + 1 => by
    have ih := nodup_nodupLists hS m
    rw [nodupLists, List.nodup_cons]
    refine ⟨fun h => ?_, List.nodup_flatMap.mpr ⟨fun b _ => ?_, ?_⟩⟩
    · simp only [List.mem_flatMap, List.mem_map] at h
      obtain ⟨a, -, l', -, h⟩ := h
      exact List.cons_ne_nil _ _ h
    · exact (ih.filter _).map (List.cons_injective)
    · refine hS.pairwise_of_forall_ne fun b _ b' _ hbb' => ?_
      intro l hl hl'
      obtain ⟨l₁, -, rfl⟩ := List.mem_map.mp hl
      obtain ⟨l₂, -, h⟩ := List.mem_map.mp hl'
      exact hbb' (List.cons.inj h).1.symm

end Lists

/-- The number of configurations with given routes: `F` flights in any order, cut into `p`
blocks, and one of `w` choices for each of the `F + p` ways. -/
def configCount (w p F : ℕ) : ℕ := F.factorial * numSplits p F * w ^ (F + p)

theorem configCount_mono {w : ℕ} (hw : 0 < w) (p : ℕ) {F F' : ℕ} (h : F ≤ F') :
    configCount w (p + 1) F ≤ configCount w (p + 1) F' :=
  Nat.mul_le_mul (Nat.mul_le_mul (Nat.factorial_le h) (numSplits_succ_mono p h))
    (Nat.pow_le_pow_right hw (by omega))

theorem configCount_mono_left {w w' : ℕ} (h : w ≤ w') (p F : ℕ) :
    configCount w p F ≤ configCount w' p F :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)

namespace ThreadConfig

variable {n p r : ℕ}

/-- **The number of return routes** on `n` cities: `ρ_n = ∑_{k=1}^{n} n!/(n-k)!`, the number of
nonempty lists of distinct cities. -/
def numRoutes (n : ℕ) : ℕ := ∑ k ∈ Finset.range n, n.descFactorial (k + 1)

theorem numNodup_self (n : ℕ) : numNodup n n = numRoutes n + 1 := by
  rw [numNodup, Finset.sum_range_succ', Nat.descFactorial_zero, numRoutes]

/-- **There are `ρ_n` return routes.** -/
theorem length_routeLists (n : ℕ) : (routeLists n).length = numRoutes n := by
  obtain ⟨rest, h, hrest⟩ := nodupLists_eq_nil_cons (List.finRange n) n
  have hlen := length_nodupLists n (List.nodup_finRange n)
  rw [h, List.length_cons, List.length_finRange, numNodup_self] at hlen
  rw [routeLists, h, List.filter_cons_of_neg (by simp), List.filter_eq_self.mpr]
  · omega
  · intro l hl
    simpa using hrest l hl

theorem length_flights (K : ThreadConfig n p r) :
    K.flights.length = ((List.finRange r).map fun k => (K.route k).length + 1).sum := by
  simp [flights, List.length_flatMap]

theorem length_prodLists_via {β : Type*} (n : ℕ) : ∀ B : List (List β),
    (prodLists (B.map fun b => listsOfLength (List.finRange n) (b.length + 1))).length =
      n ^ (B.flatten.length + B.length)
  | [] => by simp [prodLists]
  | b :: B => by
    have ih := length_prodLists_via n B
    rw [length_prodLists] at ih
    rw [length_prodLists, List.map_cons, List.map_cons, List.prod_cons, ih, length_listsOfLength,
      List.length_finRange, ← pow_add]
    congr 1
    simp only [List.flatten_cons, List.length_append, List.length_cons]
    omega

theorem sum_splits_via {β : Type*} (n p : ℕ) (π : List β) :
    ((splits p π).map fun B =>
      (prodLists (B.map fun b => listsOfLength (List.finRange n) (b.length + 1))).length).sum =
      numSplits p π.length * n ^ (π.length + p) := by
  have h : ∀ B ∈ splits p π,
      (prodLists (B.map fun b => listsOfLength (List.finRange n) (b.length + 1))).length =
        n ^ (π.length + p) := fun B hB => by
    obtain ⟨h₁, h₂⟩ := mem_splits.mp hB
    rw [length_prodLists_via, h₂, h₁]
  rw [List.map_congr_left h, List.map_const', List.sum_replicate, smul_eq_mul, length_splits]

/-- **The number of listed configurations, exactly**: for every list of `r` routes with `F`
flights in all, `F!` orders of the flights, the cuts into `p` blocks, and `n` cities for each of
the `F + p` ways. -/
theorem length_enumFrom (z : Fin n) (p r : ℕ) : (enumFrom z p r).length =
    ((listsOfLength (routeLists n) r).map fun R =>
      configCount n p (ofLists (p := p) (r := r) z R [] []).flights.length).sum := by
  simp only [enumFrom, List.length_flatMap, List.length_map, sum_splits_via]
  refine congrArg List.sum (List.map_congr_left fun R _ => ?_)
  have h : ∀ π ∈ (ofLists (p := p) (r := r) z R [] []).flights.permutations',
      numSplits p π.length * n ^ (π.length + p) =
        numSplits p (ofLists (p := p) (r := r) z R [] []).flights.length *
          n ^ ((ofLists (p := p) (r := r) z R [] []).flights.length + p) := fun π hπ => by
    rw [(List.mem_permutations'.mp hπ).length_eq]
  rw [List.map_congr_left h, List.map_const', List.sum_replicate, smul_eq_mul,
    ← (List.permutations_perm_permutations' _).length_eq, List.length_permutations, configCount,
    Nat.mul_assoc]

/-- The routes of a listed family have at most `r (n + 1)` flights. -/
theorem length_flights_le (z : Fin n) {R : List (List (Fin n))}
    (hR : R ∈ listsOfLength (routeLists n) r) :
    (ofLists (p := p) (r := r) z R [] []).flights.length ≤ r * (n + 1) := by
  obtain ⟨hlen, hmem⟩ := mem_listsOfLength.mp hR
  rw [length_flights]
  have := sum_map_le_length_mul (List.finRange r)
    (fun k => ((ofLists (p := p) (r := r) z R [] []).route k).length + 1) (n + 1) fun k _ => by
      have hk : R.getD k [] ∈ routeLists n := hmem _ (getD_mem (by omega) _)
      have := (mem_routeLists.mp hk).1.length_le_card
      simp only [Fintype.card_fin] at this
      exact Nat.succ_le_succ this
  simpa using this

/-- **The counting bound on the family** (Corollary 3.3 of the thread paper, made explicit):
the list of the thread configurations for `n` cities, `p + 1` planes and `r` routes has at most
`ρ_n ^ r · F! · C(F + p, p) · n ^ (F + p + 1)` configurations, with `F = r (n + 1)`. -/
theorem length_enum_le (n p r : ℕ) :
    (enum n (p + 1) r).length ≤ numRoutes n ^ r * configCount n (p + 1) (r * (n + 1)) := by
  cases n with
  | zero => simp [enum]
  | succ n =>
    rw [enum, length_enumFrom]
    refine (sum_map_le_length_mul _ _ (configCount (n + 1) (p + 1) (r * (n + 1 + 1)))
      fun R hR => configCount_mono (Nat.succ_pos n) p (length_flights_le 0 hR)).trans ?_
    rw [length_listsOfLength, length_routeLists]

/-- **The number of listed configurations**, computed without the list: the sum, over the lists
of `r` routes, of `configCount` at their number of flights. -/
def numConfigs : (n p r : ℕ) → ℕ
  | 0, 0, 0 => 1
  | 0, _, _ => 0
  | n + 1, p, r => ((listsOfLength (routeLists (n + 1)) r).map fun R =>
      configCount (n + 1) p (ofLists (p := p) (r := r) 0 R [] []).flights.length).sum

/-- **The length of the list of the thread configurations.** -/
theorem length_enum : ∀ n p r : ℕ, (enum n p r).length = numConfigs n p r
  | 0, 0, 0 => rfl
  | 0, 0, _ + 1 => rfl
  | 0, _ + 1, _ => rfl
  | _ + 1, p, r => length_enumFrom 0 p r

/-- Without plane there is no configuration, unless there is no route. -/
theorem enum_zero_planes (n r : ℕ) : enum n 0 (r + 1) = [] := by
  refine List.eq_nil_iff_forall_not_mem.mpr fun K hK => ?_
  have h := (valid_of_mem_enum hK).blocks
  have h0 : ((0 : Fin (r + 1)), 0) ∈ K.flights := K.mem_flights.mpr (Nat.zero_le _)
  simpa using h.mem_iff.mpr h0

end ThreadConfig

namespace GThreadConfig

variable {n p r : ℕ}

theorem le_foldr_max : ∀ {l : List ℕ} {x : ℕ}, x ∈ l → x ≤ l.foldr max 0
  | y :: l, x, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact (le_foldr_max h).trans (le_max_right _ _)

/-- **The largest number of simple paths** of the graph between two locations. -/
def maxWays (U : FlightGraph n) : ℕ :=
  ((allLocs n).flatMap fun a => (allLocs n).map fun b => (wayLists U a b).length).foldr max 0

theorem length_wayLists_le (U : FlightGraph n) (a b : Loc n) :
    (wayLists U a b).length ≤ maxWays U :=
  le_foldr_max (List.mem_flatMap.mpr ⟨a, mem_allLocs a, List.mem_map.mpr ⟨b, mem_allLocs b, rfl⟩⟩)

/-- A location is joined to itself by one simple path, without flight. -/
theorem one_le_maxWays (U : FlightGraph n) : 1 ≤ maxWays U := by
  refine le_trans (le_of_eq ?_) (length_wayLists_le U .ci .ci)
  simp [wayLists, simplePaths, simplePathsFrom]

theorem length_wayChoices_le (U : FlightGraph n) (S : ThreadConfig n 0 r) :
    ∀ (fs : List (Fin r × ℕ)) (a : Loc n),
      (wayChoices U S a fs).length ≤ maxWays U ^ (fs.length + 1)
  | [], a => by simpa [wayChoices] using length_wayLists_le U a .cg
  | f :: fs, a => by
    simp only [wayChoices, List.length_flatMap, List.length_map, List.length_cons]
    refine (sum_map_le_length_mul _ _ _ fun w _ => length_wayChoices_le U S fs (S.dest f)).trans ?_
    rw [pow_succ _ (fs.length + 1), Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (length_wayLists_le U a _)

theorem length_prodLists_wayChoices_le (U : FlightGraph n) (S : ThreadConfig n 0 r) :
    ∀ B : List (List (Fin r × ℕ)),
      (prodLists (B.map fun b => wayChoices U S .ci b)).length ≤
        maxWays U ^ (B.flatten.length + B.length)
  | [] => by simp [prodLists]
  | b :: B => by
    have ih := length_prodLists_wayChoices_le U S B
    rw [length_prodLists] at ih
    rw [length_prodLists, List.map_cons, List.map_cons, List.prod_cons]
    refine (Nat.mul_le_mul (length_wayChoices_le U S b .ci) ih).trans (le_of_eq ?_)
    rw [← pow_add]
    congr 1
    simp only [List.flatten_cons, List.length_append, List.length_cons]
    omega

/-! ### A return route is a simple path from `C_G` to `C_I` -/

/-- The `i`-th location of a route after its origin: its `i`-th city, `C_I` after the last. -/
def routeLoc (l : List (Fin n)) (i : ℕ) : Loc n := (skelOf (r := 1) [l]).dest (0, i)

theorem routeLoc_cons_succ (x : Fin n) (l : List (Fin n)) (i : ℕ) :
    routeLoc (x :: l) (i + 1) = routeLoc l i := rfl

theorem routeLoc_cons_zero (x : Fin n) (l : List (Fin n)) : routeLoc (x :: l) 0 = .city x := rfl

/-- The flights from `a` through the cities `l` to `C_I` are a walk of the graph iff each of
them is a flight. -/
theorem isWalk_route_iff (U : FlightGraph n) : ∀ (l : List (Fin n)) (a : Loc n),
    U.IsWalk a (l.map .city ++ [.ci]) ↔
      ∀ i < l.length + 1, (U.dur (if i = 0 then a else routeLoc l (i - 1)) (routeLoc l i)).isSome
  | [], a => by
    simp only [List.map_nil, List.nil_append, FlightGraph.IsWalk, and_true, List.length_nil,
      Nat.zero_add, Nat.lt_one_iff, forall_eq, ↓reduceIte]
    rfl
  | x :: l, a => by
    rw [List.map_cons, List.cons_append, FlightGraph.IsWalk, isWalk_route_iff U l (.city x),
      List.length_cons, Nat.forall_lt_succ_left (n := l.length + 1)]
    refine and_congr Iff.rfl (forall₂_congr fun i _ => ?_)
    cases i with
    | zero => simp [routeLoc_cons_zero, routeLoc_cons_succ]
    | succ i => simp [routeLoc_cons_succ]

theorem routeOK_iff_isWalk (U : FlightGraph n) (l : List (Fin n)) :
    RouteOK U l ↔ U.IsWalk .cg (l.map .city ++ [.ci]) := by
  rw [isWalk_route_iff]
  refine forall₂_congr fun i _ => ?_
  cases i <;> rfl

/-- **A return route of the list is a simple path of the graph from `C_G` to `C_I`**, with the
cities of the route and `C_I` as landings. -/
theorem isWay_of_mem_routeLists {U : FlightGraph n} {l : List (Fin n)} (h : l ∈ routeLists U) :
    U.IsWay .cg (l.map .city ++ [.ci]) .ci := by
  obtain ⟨hnd, hok⟩ := mem_routeLists.mp h
  refine ⟨(routeOK_iff_isWalk U l).mp hok, walkEnd_append _ _ _ _, ?_⟩
  have hinj : Function.Injective (Loc.city : Fin n → Loc n) := fun _ _ h => Loc.city.inj h
  rw [List.nodup_cons, List.nodup_append]
  simp [hnd.map hinj]

/-- **There are at most as many return routes as simple paths from `C_G` to `C_I`.** -/
theorem length_routeLists_le_wayLists (U : FlightGraph n) :
    (routeLists U).length ≤ (wayLists U .cg .ci).length := by
  have hinj : Function.Injective fun l : List (Fin n) => l.map Loc.city ++ [Loc.ci] :=
    fun l₁ l₂ h => List.map_injective_iff.mpr (fun _ _ h => Loc.city.inj h)
      (List.append_cancel_right h)
  have hnd : (routeLists U).Nodup := (nodup_nodupLists (List.nodup_finRange n) n).filter _
  have := (List.subperm_of_subset (hnd.map hinj) fun w hw => by
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hw
    exact mem_wayLists.mpr (isWay_of_mem_routeLists hl)).length_le
  simpa using this

theorem length_routeLists_le_maxWays (U : FlightGraph n) : (routeLists U).length ≤ maxWays U :=
  (length_routeLists_le_wayLists U).trans (length_wayLists_le U .cg .ci)

/-- A return route of the graph is a list of distinct cities: there are at most `ρ_n + 1` of
them (the `ρ_n` routes of a network and the flight `C_G → C_I`). -/
theorem length_routeLists_le (U : FlightGraph n) :
    (routeLists U).length ≤ ThreadConfig.numRoutes n + 1 := by
  have h := length_nodupLists n (List.nodup_finRange n)
  rw [List.length_finRange, ThreadConfig.numNodup_self] at h
  exact h ▸ List.length_filter_le _ _

/-- The routes of a listed family have at most `r (n + 1)` flights. -/
theorem length_flights_skelOf_le {U : FlightGraph n} {R : List (List (Fin n))}
    (hR : R ∈ listsOfLength (routeLists U) r) :
    (skelOf (r := r) R).flights.length ≤ r * (n + 1) := by
  obtain ⟨hlen, hmem⟩ := mem_listsOfLength.mp hR
  rw [ThreadConfig.length_flights]
  have := sum_map_le_length_mul (List.finRange r)
    (fun k => ((skelOf (r := r) R).route k).length + 1) (n + 1) fun k _ => by
      have hk : R.getD k [] ∈ routeLists U := hmem _ (getD_mem (by omega) _)
      have := (mem_routeLists.mp hk).1.length_le_card
      simp only [Fintype.card_fin] at this
      exact Nat.succ_le_succ this
  simpa using this

/-- **The counting bound on a flight graph**: with `σ` return routes and at most `ω` simple
paths between two locations, the list of the thread configurations on the graph for `p + 1`
planes and `r` routes has at most `σ ^ r · F! · C(F + p, p) · ω ^ (F + p + 1)` configurations,
with `F = r (n + 1)`. -/
theorem length_enum_le (U : FlightGraph n) (p r : ℕ) :
    (enum U (p + 1) r).length ≤
      (routeLists U).length ^ r * configCount (maxWays U) (p + 1) (r * (n + 1)) := by
  simp only [enum, List.length_flatMap, List.length_map]
  refine (sum_map_le_length_mul _ _ (configCount (maxWays U) (p + 1) (r * (n + 1)))
    fun R hR => ?_).trans (by rw [length_listsOfLength])
  refine le_trans ?_ (configCount_mono (one_le_maxWays U) p (length_flights_skelOf_le hR))
  set fl := (skelOf (r := r) R).flights with hfl
  have hπ : ∀ π ∈ fl.permutations', ((splits (p + 1) π).map fun B =>
      (prodLists (B.map fun b => wayChoices U (skelOf R) .ci b)).length).sum ≤
        numSplits (p + 1) fl.length * maxWays U ^ (fl.length + (p + 1)) := fun π hπ => by
    have hlen : π.length = fl.length := (List.mem_permutations'.mp hπ).length_eq
    refine (sum_map_le_length_mul _ _ (maxWays U ^ (fl.length + (p + 1))) fun B hB => ?_).trans
      (by rw [length_splits, hlen])
    obtain ⟨h₁, h₂⟩ := mem_splits.mp hB
    have := length_prodLists_wayChoices_le U (skelOf (r := r) R) B
    rwa [h₂, h₁, hlen] at this
  refine (sum_map_le_length_mul _ _ _ hπ).trans (le_of_eq ?_)
  rw [← (List.permutations_perm_permutations' _).length_eq, List.length_permutations, configCount,
    Nat.mul_assoc]

/-- The same bound with the number of return routes bounded by `ρ_n + 1`. -/
theorem length_enum_le_numRoutes (U : FlightGraph n) (p r : ℕ) :
    (enum U (p + 1) r).length ≤
      (ThreadConfig.numRoutes n + 1) ^ r * configCount (maxWays U) (p + 1) (r * (n + 1)) :=
  (length_enum_le U p r).trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (length_routeLists_le U) r))

/-- **The counting bound on a flight graph, by the numbers of simple paths alone**: with at
most `ω` simple paths between two locations, the list for `p + 1` planes and `r` routes has at
most `ω ^ r · F! · C(F + p, p) · ω ^ (F + p + 1)` configurations, with `F = r (n + 1)`. -/
theorem length_enum_le_maxWays (U : FlightGraph n) (p r : ℕ) :
    (enum U (p + 1) r).length ≤ maxWays U ^ r * configCount (maxWays U) (p + 1) (r * (n + 1)) :=
  (length_enum_le U p r).trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (length_routeLists_le_maxWays U) r))

end GThreadConfig

/-! ### The number of points of the computed fronts -/

theorem length_insertMinimal_le (x : ℕ × ℕ) (F : List (ℕ × ℕ)) :
    (insertMinimal x F).length ≤ F.length + 1 := by
  unfold insertMinimal
  split_ifs
  · omega
  · exact Nat.succ_le_succ (List.length_filter_le _ _)

/-- The minimal points of a list are at most as many as its points. -/
theorem length_minimalList_le : ∀ S : List (ℕ × ℕ), (minimalList S).length ≤ S.length
  | [] => le_rfl
  | x :: S => (length_insertMinimal_le x (minimalList S)).trans
      (Nat.succ_le_succ (length_minimalList_le S))

variable {n p r : ℕ}

/-- **The computed front of the thread configurations has at most as many points as the list
has configurations.** -/
theorem length_threadFront_le (N : Network n) (c : Fin n → ℕ) :
    (threadFront N c p r).length ≤ ThreadConfig.numConfigs n p r :=
  (length_minimalList_le _).trans
    ((List.length_filterMap_le _ _).trans (ThreadConfig.length_enum n p r).le)

/-- **The computed front of a flight graph has at most as many points as the list has
configurations.** -/
theorem length_gThreadFront_le (U : FlightGraph n) (c : Fin n → ℕ) :
    (gThreadFront U c p r).length ≤ (GThreadConfig.enum U p r).length :=
  (length_minimalList_le _).trans (List.length_filterMap_le _ _)

end ZenoFront
