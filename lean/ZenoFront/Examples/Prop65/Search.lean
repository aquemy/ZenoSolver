/-
Copyright (c) 2026 Hother. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ZenoFront.Scheduled.SearchGap
public import Mathlib.Algebra.Order.Ring.WithTop

/-!
# Proposition 5.7: the instance and its search

The instance of Proposition 5.7 (`Prop65.d`, `Prop65.db`, `Prop65.c`) and the exhaustive search of a
`search` gap below makespan 74 for configurations cheaper than 18 (`Prop65.search73`), split by the
option of the first plane (`Prop65.firstOK`, `Prop65.search73_closed_eq`). The kernel decides the
eight pieces `Prop65.search73_<k>` in the files `Prop65/Search<k>.lean` and the list of the options
(`Prop65.opts73_eq`) in `Prop65/SearchOpts.lean`. These files import this one only, so that they
are built in parallel. `Prop65.lean` puts them together.
-/

@[expose] public section

namespace ZenoFront

namespace Prop65

/-- The durations to `C_I` of Proposition 5.7, `d = (3, 19)`. -/
def d : Fin 2 → ℕ := ![3, 19]

/-- The durations to `C_G`, `d̄ = (3, 11)`. -/
def db : Fin 2 → ℕ := ![3, 11]

/-- The landing costs, `c = (5, 1)`. -/
def c : Fin 2 → ℕ := ![5, 1]

/-! #### The search below makespan 74, split for the kernel -/

/-- The exhaustive search of a `search` gap below makespan 74 (level 73), for configurations
cheaper than 18. -/
def search73 : SearchData 2 := ⟨d, db, c, 4, 10, 73, ((18 : ℕ) : WithTop ℕ)⟩

/-- The plane options of the search (`search73.opts`), as a literal. -/
def opts73 : List (POpt 2) :=
  [
    ([], [], [0]), ([], [], [0, 0, 0]), ([], [], [0, 0, 1]), ([], [], [0, 1, 1]),
    ([], [], [1]), ([], [0], [0]), ([], [0], [0, 0, 1]), ([], [0], [0, 1, 1]),
    ([], [0], [1]), ([], [0, 0], [0]), ([], [0, 0], [1]), ([], [0, 0, 0], [1]),
    ([], [0, 0, 0, 1], [1]), ([], [0, 0, 1], [0]), ([], [0, 0, 1], [1]), ([], [0, 0, 1, 0], [1]),
    ([], [0, 0, 1, 1], [0]), ([], [0, 1], [0]), ([], [0, 1], [0, 0, 1]), ([], [0, 1], [1]),
    ([], [0, 1, 0], [0]), ([], [0, 1, 0], [1]), ([], [0, 1, 0, 0], [1]), ([], [0, 1, 0, 1], [0]),
    ([], [0, 1, 1], [0]), ([], [0, 1, 1, 0], [0]), ([], [1], [0]), ([], [1], [0, 0, 0]),
    ([], [1], [0, 0, 1]), ([], [1], [1]), ([], [1, 0], [0]), ([], [1, 0], [0, 0, 1]),
    ([], [1, 0], [1]), ([], [1, 0, 0], [0]), ([], [1, 0, 0], [1]), ([], [1, 0, 0, 0], [1]),
    ([], [1, 0, 0, 1], [0]), ([], [1, 0, 1], [0]), ([], [1, 0, 1, 0], [0]), ([], [1, 1], [0]),
    ([], [1, 1], [0, 0, 0]), ([], [1, 1, 0], [0]), ([], [1, 1, 0, 0], [0]), ([], [1, 1, 1], [0]),
    ([0], [], [0]), ([0], [], [0, 0, 1]), ([0], [], [0, 1, 1]), ([0], [], [1]),
    ([0], [0], [0]), ([0], [0], [1]), ([0], [0, 0], [1]), ([0], [0, 0, 1], [1]),
    ([0], [0, 1], [0]), ([0], [0, 1], [1]), ([0], [0, 1, 0], [1]), ([0], [0, 1, 1], [0]),
    ([0], [1], [0]), ([0], [1], [0, 0, 1]), ([0], [1], [1]), ([0], [1, 0], [0]),
    ([0], [1, 0], [1]), ([0], [1, 0, 0], [1]), ([0], [1, 0, 1], [0]), ([0], [1, 1], [0]),
    ([0], [1, 1, 0], [0]), ([0, 0], [], [0]), ([0, 0], [], [1]), ([0, 0], [0], [1]),
    ([0, 0], [0, 1], [1]), ([0, 0], [1], [0]), ([0, 0], [1], [1]), ([0, 0], [1, 0], [1]),
    ([0, 0], [1, 1], [0]), ([0, 0, 0], [], [1]), ([0, 0, 0], [1], [1]), ([0, 0, 1], [], [0]),
    ([0, 1], [], [0]), ([0, 1], [0], [0]), ([0, 1], [1], [0]), ([0, 1, 0], [], [0]),
    ([1], [], [0]), ([1], [], [0, 0, 0]), ([1], [], [1]), ([1], [0], [0]),
    ([1], [0, 0], [0]), ([1], [0, 1], [0]), ([1], [1], [0]), ([1], [1, 0], [0]),
    ([1, 0], [], [0]), ([1, 0], [0], [0]), ([1, 0], [1], [0]), ([1, 0, 0], [], [0])
  ]

/-- The test of one tuple of plane options: not a full configuration, or every assignment of its
pick-ups to drop-offs has a closed form above the level. -/
def tupleOK (D : SearchData 2) (tu : List (POpt 2)) : Bool :=
  !D.full tu || (SearchData.assignments (SearchData.pickSlots tu) (SearchData.dropSlots tu)).all
    fun asg => decide (D.T < D.tmplOf tu asg)

/-- The search restricted to the tuples whose first plane takes the option `o`. -/
def firstOK (D : SearchData 2) (os : List (POpt 2)) (o : POpt 2) : Bool :=
  if ((0 + D.optCost o : ℕ) : WithTop ℕ) < D.C ∧ SearchData.optLand (n := 2) o ≤ D.s then
    ((D.tuples os 3 (0 + D.optCost o) (D.s - SearchData.optLand (n := 2) o)).map (o :: ·)).all
      (tupleOK D)
  else true

/-- The search of `search73` splits by the option of the first plane. -/
theorem search73_closed_eq :
    search73.closed = search73.opts.all (firstOK search73 search73.opts) := by
  change (search73.tuples search73.opts 4 0 10).all (tupleOK search73) = _
  rw [SearchData.tuples, List.all_flatMap]
  congr 1
  funext o
  unfold firstOK
  split_ifs <;> first | rfl | (exfalso; tauto)

theorem all_drop_of_take {α : Type*} (l : List α) (F : α → Bool) (a b : ℕ)
    (h₁ : ((l.drop a).take b).all F = true) (h₂ : (l.drop (a + b)).all F = true) :
    (l.drop a).all F = true := by
  rw [← List.take_append_drop b (l.drop a), List.all_append, h₁, List.drop_drop, h₂]
  rfl

end Prop65

end ZenoFront
